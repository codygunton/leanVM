module

public meta import ProverAsm.Runtime.X64.Spawn.Contract
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringFromVec
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CStringFromVec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import all Elf.X64.Sym.Basic
import all Kraken.X64.Semantics
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `CString::_from_vec_unchecked` meets its contract

It puts a zero byte after the text. With a byte to spare it writes the byte and gives the rest of the block back
(`realloc`, or nothing to do if there is one byte); with none it grows the block by one byte (`finish_grow`) and writes
the byte then.

## The walks

Regions: `0` the frame, 64 bytes below the entry's RSP and the return address. The entry's walk stops where it has read
the `Vec` (`1`, read only) and compared: `11`, a byte to spare, and `33`, none. Then `1` is the byte after the text,
where it writes the zero. The cuts are the calls' returns, `22` and `41`, and `28`, the length `2 ^ 64 - 1`.
-/

namespace ProverAsm.Runtime.Spawn.CStrFromVec

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.CStringFromVec (code jumpTargets)

@[expose] public section

/-- The `Vec`: its capacity, address and length. -/
def vec : List Write := [⟨1, 0, 8, .var 0⟩, ⟨1, 8, 8, .var 1⟩, ⟨1, 16, 8, .var 2⟩]

/-- The entry. -/
def entryS : SState :=
  { init [72, 24] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] with known := vec, roRegions := [1] }

/-- The registers after the entry's walk. -/
def regs11 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56), (.rcx, .var 0), (.r15, .var 2)]

/-- A byte to spare, or none: the `Vec` read only. -/
def atS : SState :=
  { init [72, 24] ((.rdi, .ptr 1 0) :: regs11) with known := vec, roRegions := [1] }

/-- A byte to spare: the `Vec`, read only, is now `2`; `1` the byte after the text; `3` the GOT slot of `realloc`. -/
def zeroS : SState :=
  { init [72, 1, 24, 8] ((.rdi, .ptr 2 0) :: regs11) [(gotLabel "realloc", 3)] []
      [((.bin .add .W64 (.var 1) (.var 2)), 1, 0)] with
    known := [⟨2, 0, 8, .var 0⟩, ⟨2, 8, 8, .var 1⟩, ⟨2, 16, 8, .var 2⟩, ⟨3, 0, 8, .label "realloc"⟩],
    roRegions := [2, 3] }

/-- After `realloc`. -/
def backS : SState := init [72] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)]

/-- After `finish_grow`: its result in the frame, `.var 0` its tag, `.var 1` the new block. -/
def grownS (t : Nat) : SState :=
  { init [72, 1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)] [] [] [((.bin .add .W64 (.var 1) (.reg .r15)), 1, 0)] with
    known := [⟨0, 8, 8, .lit t⟩, ⟨0, 16, 8, .var 1⟩] }

/-- After a failed `finish_grow`. -/
def failS : SState :=
  { init [72] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)] with known := [⟨0, 8, 8, .lit 1⟩, ⟨0, 16, 8, .lit 1⟩] }

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [11, 33] 0 entryS
sym_walk w11 := run code jumpTargets [28] 11 zeroS
sym_walk w22 := run code jumpTargets [] 22 backS
sym_walk w33 := run code jumpTargets [] 33 atS
sym_walk w41 := run code jumpTargets [] 41 (grownS 0)
sym_walk w41f := run code jumpTargets [] 41 failS

@[expose] public section

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m0 .rbx), (40, reg m0 .r14), (48, reg m0 .r15), (56, reg m0 .rbp), (64, (retOf m0).toBitVec)]

/-- The `Vec`'s words. -/
def vr (cap : Nat) (p : BitVec 64) (n : Nat) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 cap
  | 1 => p
  | _ => BitVec.ofNat 64 n

/-- The contract's precondition. -/
structure Entry [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap n : Nat)
    (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 (bufBlk p cap) m0
  vc : CallerBytes σ0 S m0 (reg m0 .rdi) 24
  vo : OffBlks (bufBlk p cap) (reg m0 .rdi) 24
  vec : VecAt m0.dmem (reg m0 .rdi) p cap n
  lt : n + 1 < 2 ^ 63

/-- **A state of the body**, holding the blocks `L`. -/
structure Mid [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap : Nat) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ L m
  rsp : reg m .rsp = frm 64 m0 + BitVec.ofNat 64 8
  rbp : reg m .rbp = frm 64 m0 + BitVec.ofNat 64 56
  r12 : reg m .r12 = reg m0 .r12
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (frm 64 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap n : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ', Eff rt S σ0 σ' NoG (bufBlk p cap)
      [(reg st.data .rax, n + 1)] m0 st.data ∧ (reg st.data .rdx).toNat = n + 1 ∧
      st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 n) = some 0 ∧
      ∀ i < n, st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)) ∨
    AllocStop st

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ σ' : RtState} {p : BitVec 64} {cap n : Nat}
  {R L : List Blk} {m0 m m1 m2 : MachineData}

omit [Host] in
theorem blk_pos (h : cap ≠ 0) : bufBlk p cap = [(p, cap)] := ite_eq_right h

/-- The block, live. -/
theorem Entry.live (he : Entry rt S σ0 p cap n m0) (h0 : cap ≠ 0) :
    (p, cap) ∈ σ0.live ∧ Mapped m0.dmem p cap ∧ NoWrap p cap ∧ cap < 2 ^ 63 := by
  obtain ⟨R, hR⟩ := he.ok.2.1
  have hl : (p, cap) ∈ σ0.live := hR.mem_iff.mpr (List.mem_append_left _ (by
    rw [blk_pos h0]
    exact List.mem_singleton_self _))
  have := he.ok.1.1.2.2.1.2.2 _ hl
  exact ⟨hl, this.1, this.2.1, Nat.lt_trans this.2.2.2.1 (by decide)⟩

/-- The numbers: the length at most the capacity, below `2 ^ 63`. -/
theorem Entry.num (he : Entry rt S σ0 p cap n m0) : n ≤ cap ∧ cap < 2 ^ 63 := by
  refine ⟨he.vec.2.2.2, ?_⟩
  by_cases h0 : cap = 0
  · rw [h0]; decide
  · exact (he.live h0).2.2.2

/-- The function, reading `rs`: its `Vec` and GOT slots. -/
theorem Entry.fn (he : Entry rt S σ0 p cap n m0) (hS : 64 ≤ S) (ls : List Label) (hl : ∀ l ∈ ls, l ∈ runtimeSyms) :
    Fn rt S 64 σ0 (bufBlk p cap) [] ((reg m0 .rdi, 24) :: ls.map fun l ↦ (gotAddr l, 8)) m0 where
  ok := he.ok
  hF := hS
  ws := fun _ h ↦ nomatch h
  wsA := List.Pairwise.nil
  rs := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨he.vc, Nat.zero_lt_succ _, he.vo⟩
    · obtain ⟨l, h, rfl⟩ := List.mem_map.mp hr
      obtain ⟨-, h2, h3⟩ := got_slot he.ok (hl l h)
      exact ⟨h2, Nat.zero_lt_succ _, h3⟩
  wr := fun _ h ↦ nomatch h

/-- The function without what it reads. -/
theorem Entry.fn0 (he : Entry rt S σ0 p cap n m0) (hS : 64 ≤ S) : Fn rt S 64 σ0 (bufBlk p cap) [] [] m0 :=
  { he.fn hS [] (fun _ h ↦ nomatch h) with rs := fun _ h ↦ (nomatch h), wr := fun _ h ↦ nomatch h }

/-- The `Vec`'s words at any state of the body. -/
theorem Entry.vec_at (he : Entry rt S σ0 p cap n m0) (hS : 64 ≤ S)
    (hB : Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ L m) :
    WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 cap).toNat ∧
      WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8 p.toNat ∧
      WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 n).toNat := by
  obtain ⟨h1, h2, h3, -⟩ := he.vec
  obtain ⟨h4, h5⟩ := he.num
  have hf := he.fn hS [] (fun _ h ↦ nomatch h)
  have hr : (reg m0 .rdi, 24) ∈ ((reg m0 .rdi, 24) :: ([] : List Label).map fun l ↦ (gotAddr l, 8)) :=
    List.mem_cons_self
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hf.rs_word hB hr (o := 0) (by simp) (at0 h1), hf.rs_word hB hr (o := 8) (by simp) h2,
    hf.rs_word hB hr (o := 16) (by simp) h3⟩

omit [Host] in
/-- The places of the saved registers. -/
theorem saves_off {q : Nat × BitVec 64} (hq : q ∈ saves m0) : 32 ≤ q.1 ∧ q.1 + 8 ≤ 72 := by
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The saved registers through a walk** that writes the frame below them. -/
theorem saved_step {wins rs : List Blk} {vars : Nat → BitVec 64} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h : Fn rt S 64 σ0 (bufBlk p cap) [] rs m0) (hB : Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ L m)
    (hw : Wins L wins) (hl : LimIn ((frm 64 m0, 64) :: ([] ++ wins)) lim)
    (hs : SameOutside m.dmem m1.dmem (InLim (env 64 [] wins rs m0 vars ret m) lim)) (ho : limLow 32 lim = true)
    (hv : ∀ q ∈ saves m0, WordAt m.dmem (frm 64 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat) :
    ∀ q ∈ saves m0, WordAt m1.dmem (frm 64 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦ by
  obtain ⟨h1, h2⟩ := saves_off hq
  refine h.keep hB hw hl hs (List.all_eq_true.mpr fun x hx ↦ ?_) (by omega) (hv q hq)
  have := List.all_eq_true.mp ho x hx
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.ble_eq] at this ⊢
  omega

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {p : BitVec 64} {cap n : Nat} {R L : List Blk}
  {m0 : MachineData}

/-- **The return** from a leaf of a walk: the block `q` in RAX, the length in RDX, the caller's registers popped. -/
theorem ret_leaf {tr : Steps} [Takes rt tr]
    (he : Entry rt S σ0 p cap n m0) (hS : 64 ≤ S) (hR : σ0.live.Perm (bufBlk p cap ++ R))
    {wins rs : List Blk} {vars : Nat → BitVec 64} {ret : BitVec 64} {m : MachineData} {st : MachineState} {Sy : SState}
    (hM : Mid rt S σ0 p cap R m0 σ L m) (hm : Match (env 64 [] wins rs m0 vars ret m) Sy st.data) {q : BitVec 64}
    (hB : Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ L st.data) (hL : L.Perm [(q, n + 1)])
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (env 64 [] wins rs m0 vars ret m)))
    (h1 : Sy.reg .rsp = some (.ptr 0 72)) (h2 : Sy.reg .rbx = some (.load 0 32 8))
    (h3 : Sy.reg .r14 = some (.load 0 40 8)) (h4 : Sy.reg .r15 = some (.load 0 48 8))
    (h5 : Sy.reg .rbp = some (.load 0 56 8)) (h6 : Sy.reg .r12 = some (.reg .r12))
    (h7 : Sy.reg .r13 = some (.reg .r13)) (hq : reg st.data .rax = q) (hn : (reg st.data .rdx).toNat = n + 1)
    (hz : st.data.dmem.get? (q + BitVec.ofNat 64 n) = some 0)
    (ht : ∀ i < n, st.data.dmem.get? (q + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)) :
    Eventually tr (Goal rt S σ0 p cap n m0) st := by
  have ld : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (env 64 [] wins rs m0 vars ret m) = q.2 := fun q hq ↦
    load_frm rfl (hM.saved q hq)
  refine .done _ (.inl ⟨ret_pc rfl (hM.saved (64, (retOf m0).toBitVec) (by simp [saves])) hpc,
    ((hm.regs .rsp _ h1).trans (ptr_frm 72)).trans (frm_ret 64 m0), σ, ?_, hn, by rw [hq]; exact hz,
    fun i hi ↦ by rw [hq]; exact ht i hi⟩)
  refine (he.fn0 hS).eff hB hR (by rw [hq]; exact hL) (fun _ h ↦ absurd h not_inBlks_nil) (fun r hr ↦ ?_)
    (hm.df.trans hM.df)
  cases r <;> first
    | (cases hr; done)
    | exact (hm.regs .rbx _ h2).trans (ld (32, reg m0 .rbx) (by simp [saves]))
    | exact (hm.regs .r14 _ h3).trans (ld (40, reg m0 .r14) (by simp [saves]))
    | exact (hm.regs .r15 _ h4).trans (ld (48, reg m0 .r15) (by simp [saves]))
    | exact (hm.regs .rbp _ h5).trans (ld (56, reg m0 .rbp) (by simp [saves]))
    | exact (hm.regs .r12 _ h6).trans hM.r12
    | exact (hm.regs .r13 _ h7).trans hM.r13

omit [Host] in
/-- The length plus one, as the code computes it. -/
theorem succ_val (h : n < 2 ^ 63) : (BitVec.ofNat 64 n + BitVec.ofNat 64 1).toNat = n + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The address of the byte after the text. -/
theorem end_window {q : BitVec 64} {c : Nat} (hn : NoWrap q c) (hc : n < c) (hL : (q, c) ∈ L) :
    Wins L [(q + BitVec.ofNat 64 n, 1)] := by
  have hn' : q.toNat + c ≤ 2 ^ 64 := hn
  refine wins_one ?_ (by decide) fun i hi ↦ ⟨_, hL, ?_⟩
  · unfold NoWrap
    rw [toNat_add_of_lt (by omega)]
    omega
  · rw [addr_add]
    exact inRange_at hn (by omega)

/-- The text's bytes through a walk that writes the byte after it, and its locals. -/
theorem text_step {q : BitVec 64} {c : Nat} {rs : List Blk} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {m m1 : MachineData} {hi : Nat} (h : Fn rt S 64 σ0 (bufBlk p cap) [] rs m0)
    (hB : Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ L m) (hn : NoWrap q c) (hc : n < c) (hL : (q, c) ∈ L)
    (h32 : hi ≤ 64)
    (hs : SameOutside m.dmem m1.dmem
      (InLim (env 64 [] [(q + BitVec.ofNat 64 n, 1)] rs m0 vars ret m) [(0, 0, hi), (1, 0, 1)])) {i : Nat}
    (hin : i < n) :
    m1.dmem.get? (q + BitVec.ofNat 64 i) = m.dmem.get? (q + BitVec.ofNat 64 i) := by
  have hn' : q.toNat + c ≤ 2 ^ 64 := hn
  refine h.zone_keep (lim := [(0, 0, hi), (1, 0, 1)]) (end_window hn hc hL)
    ⟨⟨_, rfl, Nat.ble_eq_true_of_le h32⟩, ⟨_, rfl, rfl⟩, trivial⟩ hs
    (hB.zone _ ⟨_, hL, inRange_at hn (by omega)⟩) fun h' ↦ ?_
  rw [inBlks_single, Sym.inRange_iff (by
      show (q + BitVec.ofNat 64 n).toNat + 1 ≤ 2 ^ 64
      rw [toNat_add_of_lt (by omega)]
      omega),
    toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)] at h'
  omega

/-- The zero byte written. -/
theorem zero_written {q : BitVec 64} {rs : List Blk} {vars : Nat → BitVec 64} {ret : BitVec 64} {m m1 : MachineData}
    {Sy : SState} (hm : Match (env 64 [] [(q + BitVec.ofNat 64 n, 1)] rs m0 vars ret m) Sy m1)
    (hw : findWrite 1 0 Sy.mem = some (.lit 0, 0)) : m1.dmem.get? (q + BitVec.ofNat 64 n) = some 0 := by
  have := hm.bytesAt_write (r := 1) (o := 0) (n := 1) (b := q + BitVec.ofNat 64 n) (sz := 1) rfl (by decide)
    (v := .lit 0) (fun i hi ↦ by obtain rfl : i = 0 := by omega
                                 exact hw) 0 (by simp)
  simpa [show ∀ E : Env, byteOf (Sym.eval E (.lit 0)) 0 = 0 from
    fun _ ↦ by simp [Sym.eval, byteOf]] using this

/-- **From `realloc`'s return.** -/
theorem back22 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 p cap n m0) (hS : 64 ≤ S)
    (hR : σ0.live.Perm (bufBlk p cap ++ R)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 22))
    (hM : Mid rt S σ0 p cap R m0 σ [if reg st.data .rax = 0 then (p, cap) else (reg st.data .rax, n + 1)] st.data)
    (hbx : (reg st.data .rbx).toNat = n + 1) (hnull : reg st.data .rax = 0 → Host.refuses)
    (hc : reg st.data .rax ≠ 0 → st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 n) = some 0 ∧
      ∀ i < n, st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)) :
    Eventually tr (Goal rt S σ0 p cap n m0) st := by
  have hf := he.fn0 hS
  have hm0 : Match (env 64 [] [] [] m0 (fun _ ↦ 0) (Host.addrOf (k + 27)).toBitVec st.data) backS st.data :=
    cut_match (sizes := [72]) (regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)]) (labs := []) (bounds := [])
      (aliases := []) (known := []) (ro := []) rfl ⟨rfl, trivial⟩
      ⟨hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 56).symm, trivial⟩ trivial trivial trivial trivial
  refine hf.step hp hM.body wins_nil w22 ⟨trivial, rfl, trivial⟩ hpc hm0 [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB _ ↦ ?_, trivial⟩
  · obtain ⟨hm, hcd, hpc'⟩ := hh
    dsimp only at hm hcd hpc'
    have hrax : reg st.data .rax ≠ 0 := fun h0 ↦
      of_decide_eq_false (eq64.symm.trans (eval_of_not_true' hcd.1)) (and64.trans h0)
    rw [ite_eq_right hrax] at hM hB
    obtain ⟨hz, ht⟩ := hc hrax
    have hkeep : ∀ i < n + 1, st'.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hL : (reg st.data .rax, n + 1) ∈ [(reg st.data .rax, n + 1)] := List.mem_singleton_self _
      have hl := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live hL)).2.1
      exact hf.zone_keep (lim := [(0, 0, 8)]) (wins_nil (L := [])) ⟨⟨_, rfl, rfl⟩, trivial⟩ hs
        (hM.body.zone _ ⟨_, hL, inRange_at hl hi⟩) not_inBlks_nil
    exact ret_leaf he hS hR hM hm hB (List.Perm.refl _) hpc' rfl rfl rfl rfl rfl rfl rfl
      (hm.regs .rax (.reg .rax) rfl) (by rw [show reg st'.data .rdx = _ from hm.regs .rdx (.reg .rbx) rfl]; exact hbx)
      (by rw [hkeep n (by omega)]; exact hz) fun i hi ↦ by rw [hkeep i (by omega)]; exact ht i hi
  · exact stop_vec hh.2.2.1 (hh.1.regs .rdi (.lit 1) rfl) (hnull
      (and64.symm.trans (of_decide_eq_true (eq64.symm.trans (eval_of_not_false' hh.2.1.1)))))
where
  /-- A condition `not c` that holds. -/
  eval_of_not_true' {E : Env} {c : SBool} (h : (SBool.not c).eval E = true) : c.eval E = false := by
    simpa only [SBool.eval, Bool.not_eq_true'] using h
  /-- A condition `not c` that fails. -/
  eval_of_not_false' {E : Env} {c : SBool} (h : (SBool.not c).eval E = false) : c.eval E = true := by
    simpa only [SBool.eval, Bool.not_eq_false'] using h

/-- **A byte to spare.** -/
theorem back11 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (hre : ReallocSpec rt S0) (he : Entry rt S σ0 p cap n m0) (hS : 64 + S0 ≤ S)
    (hR : σ0.live.Perm (bufBlk p cap ++ R)) (hlt : n < cap) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 11))
    (hM : Mid rt S σ0 p cap R m0 σ0 (bufBlk p cap) st.data) (hdi : reg st.data .rdi = reg m0 .rdi)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 cap) (h15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (ht : ∀ i < cap, st.data.dmem.get? (p + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)) :
    Eventually tr (Goal rt S σ0 p cap n m0) st := by
  have hS' : 64 ≤ S := by omega
  have h0 : cap ≠ 0 := by omega
  obtain ⟨-, h63⟩ := he.num
  obtain ⟨hl, hmp, hnw, -⟩ := he.live h0
  have hf := he.fn hS' ["realloc"] (by simp [runtimeSyms])
  have hL : (p, cap) ∈ bufBlk p cap := by rw [blk_pos h0]; exact List.mem_singleton_self _
  have hw : Wins (bufBlk p cap) [(p + BitVec.ofNat 64 n, 1)] := end_window hnw hlt hL
  obtain ⟨v1, v2, v3⟩ := he.vec_at hS' hM.body
  have hslot := (got_slot he.ok (l := "realloc") (by simp [runtimeSyms])).1
  have hslot' := hf.rs_word hM.body (r := (gotAddr "realloc", 8)) (by simp) (o := 0) (by simp) (at0 hslot)
  obtain ⟨ret, hret⟩ : ∃ r, r = (Host.addrOf (k + 22)).toBitVec := ⟨_, rfl⟩
  have hm0 : Match (env 64 [] [(p + BitVec.ofNat 64 n, 1)] ((reg m0 .rdi, 24) :: ["realloc"].map fun l ↦ (gotAddr l, 8))
      m0 (vr cap p n) ret st.data) zeroS st.data :=
    cut_match (sizes := [72, 1, 24, 8]) (regs := (.rdi, .ptr 2 0) :: regs11) (labs := [(gotLabel "realloc", 3)])
      (bounds := []) (aliases := [((.bin .add .W64 (.var 1) (.var 2)), 1, 0)])
      (known := [⟨2, 0, 8, .var 0⟩, ⟨2, 8, 8, .var 1⟩, ⟨2, 16, 8, .var 2⟩, ⟨3, 0, 8, .label "realloc"⟩]) (ro := [2, 3])
      rfl ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨hdi.trans (BitVec.add_zero _).symm, hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 56).symm, hcx, h15,
        trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨add64.trans (BitVec.add_zero _).symm, trivial⟩
      ⟨⟨_, _, rfl, rfl, v1⟩, ⟨_, _, rfl, rfl, v2⟩, ⟨_, _, rfl, rfl, v3⟩, ⟨_, _, rfl, rfl, hslot'⟩, trivial⟩
  have hbx : ∀ {st' : MachineState} {r : Reg64} {Sy : SState},
      Match (env 64 [] [(p + BitVec.ofNat 64 n, 1)] ((reg m0 .rdi, 24) :: ["realloc"].map fun l ↦ (gotAddr l, 8)) m0
        (vr cap p n) ret st.data) Sy st'.data →
      Sy.reg r = some (.bin .add .W64 (.var 2) (.lit 1)) → (reg st'.data r).toNat = n + 1 := fun hm hr ↦ by
    rw [show reg _ _ = _ from hm.regs _ _ hr, add64]
    exact succ_val (by omega)
  refine hf.step hp hM.body hw w11 ⟨trivial, trivial, hret, trivial⟩ hpc hm0 [(0, 0, 8), (1, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, fun st' hh _ _ ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · -- No byte to give back.
    have hc : cap = n + 1 := by
      have h1 := hcd.1
      simp only [SBool.eval, Bool.or_eq_true] at h1
      have e1 : (Sym.var 0).eval (env 64 [] [(p + BitVec.ofNat 64 n, 1)]
        ((reg m0 .rdi, 24) :: ["realloc"].map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n)
        ret st.data) = BitVec.ofNat 64 cap := rfl
      have e2 : ((Sym.bin .add .W64 (.var 2) (.lit 1)).eval (env 64 [] [(p + BitVec.ofNat 64 n, 1)]
        ((reg m0 .rdi, 24) :: ["realloc"].map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n)
        ret st.data)).toNat = n + 1 := by rw [add64]; exact succ_val (by omega)
      have e3 : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rcases h1 with h1 | h1
      · have h1 := of_decide_eq_true (ult64.symm.trans h1)
        rw [e1, e2, e3] at h1
        omega
      · have h1 := congrArg BitVec.toNat (of_decide_eq_true (eq64.symm.trans h1))
        rw [e1, e2, e3] at h1
        exact h1
    refine ret_leaf (q := p) he hS' hR hM hm hB (.of_eq (by rw [blk_pos h0, hc])) hpc' rfl rfl rfl rfl rfl rfl rfl
      (hm.regs .rax (.var 1) rfl) (hbx hm rfl) (zero_written hm (by decide +kernel)) fun i hi ↦ ?_
    rw [text_step hf hM.body hnw hlt hL (by decide) hs hi]
    exact ht i (by omega)
  · -- A length of `2 ^ 64 - 1`: there is none.
    have h1 := congrArg BitVec.toNat (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hcd.1)))
    rw [add64] at h1
    have h2 := succ_val (n := n) (by omega)
    exact absurd (h2.symm.trans h1) (by simp [Sym.eval])
  · -- `realloc`.
    have hrsp : rspOf st'.data = frm 64 m0 :=
      (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
    have hrdi : reg st'.data .rdi = p := hm.regs .rdi (.var 1) rfl
    have hrsi := hbx hm (r := .rsi) rfl
    have hsv := saved_step (lim := [(0, 0, 8), (1, 0, 1)]) hf hM.body hw
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ hs rfl hM.saved
    have hd := hm.df.trans hM.df
    have hpm : (bufBlk p cap).Perm ([(p, cap)] ++ []) := .of_eq (blk_pos h0)
    have hok := hf.callOk hB hrsp hS (by decide) hd (tk := bufBlk p cap) (L' := []) (.of_eq (List.append_nil _).symm)
    have hcb := hB.blk hf.pre hf.take_off hrsp hS hL
    refine Eventually.bindR (lib_apply rt (hre σ0 cap) hpc'.1 (by
      refine ⟨hok.1.1, ?_, ?_, ?_, ?_, by rw [hrsi]; omega, (by call_rule hd)⟩ <;> rw [hrdi]
      · exact hl
      · exact hcb.1
      · exact hnw
      · exact fun i hi ↦ (hcb.2.2 i hi).2)) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
    obtain ⟨σ1, h5, h6⟩ := h3
    rw [hrdi, hrsi] at h5
    have e : Eff rt S0 σ0 σ1 NoG [(p, cap)] [if reg st2.data .rax = 0 then (p, cap) else (reg st2.data .rax, n + 1)]
        st'.data st2.data := Eff.of_realloc h6 h4 (h5.imp id fun ⟨h, h', h'', _, _, h'''⟩ ↦ ⟨h, h', h'', h'''⟩)
    have hB2 := hf.back hB e hrsp hS (L' := []) hpm fun _ h ↦ h.elim
    rw [List.append_nil] at hB2
    have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
    refine back22 hp he hS' hR (h1.trans hpc'.2) ⟨hB2, ?_, ?_, ?_, ?_, h4, fun q hq ↦ ?_⟩ ?_
      (fun h0 ↦ (h5.resolve_right fun h ↦ h.1 h0).2.2.2) fun hne ↦ ?_
    · exact h2.trans (by rw [hrsp])
    · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 56) rfl).trans (ptr_frm 56))
    · exact (reg2 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hM.r12)
    · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
    · have := saves_off hq
      exact hf.call_frm hB e hrsp hS (L' := []) hpm (by omega) (fun _ _ h ↦ h) (hsv q hq)
    · rw [reg2 .rbx rfl]
      exact hbx hm rfl
    · obtain ⟨-, -, -, -, hby, -⟩ := h5.resolve_left fun h ↦ hne h.1
      have hget : ∀ i < n + 1, st2.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
          st'.data.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by
        have := hby i (by simp [NativeRustcX64.bytesOf]; omega)
        rw [this]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hcb.1 i (by omega))
        rw [hx, Option.getD_some]
      refine ⟨(hget n (by omega)).trans (zero_written hm (by decide +kernel)), fun i hi ↦ ?_⟩
      rw [hget i (by omega), text_step hf hM.body hnw hlt hL (by decide) hs hi]
      exact ht i (by omega)

/-- **From `finish_grow`'s return**, grown. -/
theorem back41 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 p cap n m0) (hS : 64 ≤ S)
    (hR : σ0.live.Perm (bufBlk p cap ++ R)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 41)) {q : BitVec 64}
    (hM : Mid rt S σ0 p cap R m0 σ [(q, n + 1)] st.data) (hbx : (reg st.data .rbx).toNat = n + 1)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (h8 : WordAt st.data.dmem (frm 64 m0 + BitVec.ofNat 64 8) 8 0)
    (h16 : WordAt st.data.dmem (frm 64 m0 + BitVec.ofNat 64 16) 8 q.toNat)
    (ht : ∀ i < n, st.data.dmem.get? (q + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)) :
    Eventually tr (Goal rt S σ0 p cap n m0) st := by
  have hf := he.fn0 hS
  have hL : (q, n + 1) ∈ [(q, n + 1)] := List.mem_singleton_self _
  have hnw := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live hL)).2.1
  have hw : Wins [(q, n + 1)] [(q + BitVec.ofNat 64 n, 1)] := end_window hnw (Nat.lt_succ_self n) hL
  have hm0 : Match (env 64 [] [(q + BitVec.ofNat 64 n, 1)] [] m0 (vr cap q n) 0 st.data) (grownS 0) st.data :=
    cut_match (sizes := [72, 1]) (regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)]) (labs := []) (bounds := [])
      (aliases := [((.bin .add .W64 (.var 1) (.reg .r15)), 1, 0)]) (known := [⟨0, 8, 8, .lit 0⟩, ⟨0, 16, 8, .var 1⟩])
      (ro := []) rfl ⟨rfl, rfl, trivial⟩ ⟨hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 56).symm, trivial⟩
      trivial trivial
      ⟨add64.trans ((congrArg (q + ·) h15).trans (BitVec.add_zero _).symm), trivial⟩
      ⟨⟨_, 0#64, rfl, rfl, h8⟩, ⟨_, _, rfl, rfl, h16⟩, trivial⟩
  refine hf.step hp hM.body hw w41 ⟨trivial, trivial⟩ hpc hm0 [(0, 0, 0), (1, 0, 1)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  refine ret_leaf he hS hR hM hm hB (List.Perm.refl _) hpc' rfl rfl rfl rfl rfl rfl rfl
    (hm.regs .rax (.var 1) rfl) (by rw [show reg st'.data .rdx = _ from hm.regs .rdx (.reg .rbx) rfl]; exact hbx)
    (zero_written hm (by decide +kernel)) fun i hi ↦ ?_
  rw [text_step hf hM.body hnw (Nat.lt_succ_self n) hL (by decide) hs hi]
  exact ht i hi

/-- **No byte to spare.** -/
theorem back33 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (hgr : GrowBytesSpecR tr rt S0) (he : Entry rt S σ0 p cap n m0)
    (hS : 64 + S0 ≤ S)
    (hR : σ0.live.Perm (bufBlk p cap ++ R)) (hc : cap = n) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 33))
    (hM : Mid rt S σ0 p cap R m0 σ0 (bufBlk p cap) st.data) (hdi : reg st.data .rdi = reg m0 .rdi)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 cap) (h15 : reg st.data .r15 = BitVec.ofNat 64 n)
    (ht : ∀ i < cap, st.data.dmem.get? (p + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)) :
    Eventually tr (Goal rt S σ0 p cap n m0) st := by
  have hS' : 64 ≤ S := by omega
  obtain ⟨-, h63⟩ := he.num
  have hf := he.fn hS' [] (fun _ h ↦ nomatch h)
  obtain ⟨v1, v2, v3⟩ := he.vec_at hS' hM.body
  have hm0 : Match (env 64 [] [] ((reg m0 .rdi, 24) :: ([] : List Label).map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n)
      (Host.addrOf (k + 41)).toBitVec st.data) atS st.data :=
    cut_match (sizes := [72, 24]) (regs := (.rdi, .ptr 1 0) :: regs11) (labs := []) (bounds := []) (aliases := [])
      (known := vec) (ro := [1]) rfl ⟨rfl, rfl, trivial⟩
      ⟨hdi.trans (BitVec.add_zero _).symm, hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 56).symm, hcx, h15,
        trivial⟩ trivial trivial trivial ⟨⟨_, _, rfl, rfl, v1⟩, ⟨_, _, rfl, rfl, v2⟩, ⟨_, _, rfl, rfl, v3⟩, trivial⟩
  refine hf.step hp hM.body wins_nil w33 ⟨rfl, trivial⟩ hpc hm0 [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hrsp : rspOf st'.data = frm 64 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : reg st'.data .rdi = frm 64 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
  have hrsi : (reg st'.data .rsi).toNat = cap := by
    rw [show reg st'.data .rsi = _ from hm.regs .rsi (.var 2) rfl, hc]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdx : reg st'.data .rdx = p := hm.regs .rdx (.var 1) rfl
  have hsucc : ∀ {r : Reg64} {Sy : SState},
      Match (env 64 [] [] ((reg m0 .rdi, 24) :: ([] : List Label).map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n)
        (Host.addrOf (k + 41)).toBitVec st.data) Sy st'.data →
      Sy.reg r = some (.bin .add .W64 (.var 2) (.lit 1)) → (reg st'.data r).toNat = n + 1 := fun hm hr ↦ by
    rw [show reg _ _ = _ from hm.regs _ _ hr, add64]
    exact succ_val (by omega)
  have hrcx := hsucc hm (r := .rcx) rfl
  have hrbx := hsucc hm (r := .rbx) rfl
  have hd := hm.df.trans hM.df
  have hsv := saved_step (lim := [(0, 0, 8)]) hf hM.body wins_nil ⟨⟨_, rfl, rfl⟩, trivial⟩ hs rfl hM.saved
  have hok := hf.callOk hB hrsp hS (by decide) hd (tk := bufBlk p cap) (L' := []) (.of_eq (List.append_nil _).symm)
  obtain ⟨ho1, ho2⟩ := hf.frm_out hB hrsp hS (o := 8) (n := 24) (by decide) (by decide)
  have hlt := he.lt
  have hG : ∀ x, InRange (frm 64 m0 + BitVec.ofNat 64 8) 24 x → Wr S [] m0 x ∨ InBlks (bufBlk p cap) x :=
    fun x hx ↦ .inl (hf.frm_wr (by decide) hx)
  have hL0 : (bufBlk p cap).Perm (bufBlk p cap ++ []) := .of_eq (List.append_nil _).symm
  refine Eventually.bindR (call_R (hgr σ0) hpc'.1 (by
    rw [hrdi, hrsi, hrdx, hrcx]
    exact ⟨hok, ho1, ho2, by omega, by omega, hlt⟩)) fun st2 ⟨h1, h2, h3⟩ ↦ ?_
  rw [hrdi, hrsi, hrdx, hrcx] at h3
  rcases h3 with ⟨hw1, hw1', href, σ1, e⟩ | ⟨hw0, σ1, q, hw8, e, hcp⟩
  · -- It failed.
    have hf0 := he.fn0 hS'
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hw1'
    have hB2 := hf.back hB e hrsp hS (L' := []) hL0 hG
    have hm2 : Match (env 64 [] [] [] m0 (fun _ ↦ 0) (Host.addrOf (k + 57)).toBitVec st2.data) failS st2.data :=
      cut_match (sizes := [72]) (regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)]) (labs := []) (bounds := [])
        (aliases := []) (known := [⟨0, 8, 8, .lit 1⟩, ⟨0, 16, 8, .lit 1⟩]) (ro := []) rfl ⟨rfl, trivial⟩
        ⟨(h2.trans (by rw [hrsp])).trans (ptr_frm 8).symm, (e.post.1.1 .rbp rfl).trans (hm.regs .rbp (.ptr 0 56) rfl),
          trivial⟩ trivial trivial trivial ⟨⟨_, 1#64, rfl, rfl, hw1⟩, ⟨_, 1#64, rfl, rfl, hw1'⟩, trivial⟩
    exact hf0.step hp hB2 wins_nil w41f ⟨rfl, trivial⟩ (h1.trans hpc'.2) hm2 [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
      (by decide +kernel) ⟨fun st3 hh _ _ ↦ stop_vec hh.2.2.1 (hh.1.regs .rdi (.lit 1) rfl) href, trivial⟩
  · -- It grew the block.
    have hB2 := hf.back hB e hrsp hS (L' := []) hL0 hG
    have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hw8
    refine back41 hp he hS' hR (h1.trans hpc'.2) (q := q) ⟨hB2, ?_, ?_, ?_, ?_, e.df, fun x hx ↦ ?_⟩ ?_ ?_ hw0 hw8
      fun i hi ↦ ?_
    · exact h2.trans (by rw [hrsp])
    · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 56) rfl).trans (ptr_frm 56))
    · exact (reg2 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hM.r12)
    · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
    · have := saves_off hx
      exact hf.call_frm hB e hrsp hS (L' := []) hL0 (by omega)
        (fun i hi ↦ hf.frm_off (by decide) (by omega) (.inr (by omega))) (hsv x hx)
    · rw [reg2 .rbx rfl]
      exact hrbx
    · exact (reg2 .r15 rfl).trans (hm.regs .r15 (.var 2) rfl)
    · rw [hcp i (by omega)]
      have hz : Zone σ0 (bufBlk p cap) m0 (p + BitVec.ofNat 64 i) := by
        have h0 : cap ≠ 0 := by omega
        refine .inr (.inr ?_)
        rw [blk_pos h0]
        exact inBlks_single.mpr (inRange_at (he.live h0).2.2.1 (by omega))
      rw [hf.zone_keep (lim := [(0, 0, 8)]) (wins_nil (L := [])) ⟨⟨_, rfl, rfl⟩, trivial⟩ hs hz not_inBlks_nil]
      exact ht i (by omega)

/-- **`CString::_from_vec_unchecked` meets its contract**, with 64 bytes of stack besides its callees' `S0`. -/
theorem cstr_from_vec_spec {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (hre : ReallocSpec rt S0) (hgr : GrowBytesSpecR tr rt S0)
    (hS : 64 + S0 ≤ S) : CStrFromVecSpecR tr rt S := by
  rintro σ0 p cap n m0 ⟨h1, h2, h3, h4, hlt⟩
  rw [show Kraken.label! cstrFromVecLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Entry rt S σ0 p cap n m0 := ⟨h1, h2, h3, h4, hlt⟩
  have hS' : 64 ≤ S := by omega
  obtain ⟨R, hR⟩ := h1.2.1
  obtain ⟨h5, h6⟩ := he.num
  have hf := he.fn hS' [] (fun _ h ↦ nomatch h)
  have hB0 : Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ0 (bufBlk p cap) m0 := Body.start hf.pre hR
  obtain ⟨v1, v2, v3⟩ := he.vec_at hS' hB0
  have hm0 : Match (env 64 [] [] ((reg m0 .rdi, 24) :: ([] : List Label).map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n) 0
      m0) entryS m0 :=
    cut_match (sizes := [72, 24]) (regs := [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := vec) (ro := [1]) rfl ⟨rfl, rfl, trivial⟩
      ⟨((ptr_frm 64).trans (frm_top 64 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
      ⟨⟨_, _, rfl, rfl, v1⟩, ⟨_, _, rfl, rfl, v2⟩, ⟨_, _, rfl, rfl, v3⟩, trivial⟩
  have hlim : LimIn ((frm 64 m0, 64) :: (([] : List Blk) ++ [])) [(0, 0, 64)] := ⟨⟨_, rfl, rfl⟩, trivial⟩
  have key : ∀ {st' : MachineState} {Sy : SState},
      Match (env 64 [] [] ((reg m0 .rdi, 24) :: ([] : List Label).map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n) 0 m0) Sy
        st'.data → Body rt σ0 (bufBlk p cap) (Wr S [] m0) R m0 σ0 (bufBlk p cap) st'.data →
      SameOutside m0.dmem st'.data.dmem (InLim (env 64 [] [] ((reg m0 .rdi, 24) ::
        ([] : List Label).map fun l ↦ (gotAddr l, 8)) m0 (vr cap p n) 0 m0) [(0, 0, 64)]) →
      Sy.reg .rsp = some (.ptr 0 8) → Sy.reg .rbp = some (.ptr 0 56) → Sy.reg .r12 = some (.reg .r12) →
      Sy.reg .r13 = some (.reg .r13) → (∀ i < 8, findWrite 0 (32 + i) Sy.mem = some (.reg .rbx, i)) →
      (∀ i < 8, findWrite 0 (40 + i) Sy.mem = some (.reg .r14, i)) →
      (∀ i < 8, findWrite 0 (48 + i) Sy.mem = some (.reg .r15, i)) →
      (∀ i < 8, findWrite 0 (56 + i) Sy.mem = some (.reg .rbp, i)) →
      Mid rt S σ0 p cap R m0 σ0 (bufBlk p cap) st'.data ∧
        ∀ i < cap, st'.data.dmem.get? (p + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i) := by
    intro st' Sy hm hB hs r1 r2 r3 r4 p1 p2 p3 p4
    have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 72 → (∀ i < 8, findWrite 0 (o + i) Sy.mem = some (.reg r, i)) →
        WordAt st'.data.dmem (frm 64 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
      word_written hm (r := 0) (b := frm 64 m0) (sz := 72) rfl ho (v := .reg r) hw
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    refine ⟨⟨hB, (hm.regs _ _ r1).trans (ptr_frm 8), (hm.regs _ _ r2).trans (ptr_frm 56), hm.regs _ _ r3,
      hm.regs _ _ r4, hm.df.trans h1.1.2.1, fun q hq ↦ ?_⟩, fun i hi ↦ ?_⟩
    · simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact pushed 32 .rbx (by decide) p1
      · exact pushed 40 .r14 (by decide) p2
      · exact pushed 48 .r15 (by decide) p3
      · exact pushed 56 .rbp (by decide) p4
      · exact hf.keep hB0 wins_nil hlim hs rfl (Nat.le_refl _) hf.ret_word
    · have h0 : cap ≠ 0 := by omega
      refine hf.zone_keep (wins_nil (L := [])) hlim hs (.inr (.inr ?_)) not_inBlks_nil
      rw [blk_pos h0]
      exact inBlks_single.mpr (inRange_at (he.live h0).2.2.1 hi)
  have hnum : BitVec.ofNat 64 cap = BitVec.ofNat 64 n ↔ cap = n := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  refine hf.step hp hB0 wins_nil wEntry ⟨trivial, trivial, trivial⟩ rfl hm0 [(0, 0, 64)] hlim (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc' <;>
    obtain ⟨hM, ht⟩ := key hm hB hs rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact back33 hp hgr he hS hR (hnum.mp (of_decide_eq_true (eq64.symm.trans hcd.1))) hpc' hM
      ((hm.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)) (hm.regs .rcx (.var 0) rfl) (hm.regs .r15 (.var 2) rfl)
      ht
  · have hne : cap ≠ n := fun h ↦ of_decide_eq_false (eq64.symm.trans hcd.1) (hnum.mpr h)
    exact back11 hp hre he hS hR (by omega) hpc' hM ((hm.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _))
      (hm.regs .rcx (.var 0) rfl) (hm.regs .r15 (.var 2) rfl) ht

#guard_axioms cstr_from_vec_spec

end

end

end ProverAsm.Runtime.Spawn.CStrFromVec
