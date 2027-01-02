module

public meta import ProverAsm.Runtime.X64.Spawn.Contract
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.Fmt.Grow
import all Kraken.X64.Semantics
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `alloc`'s `finish_grow` for bytes meets its contract

It takes a new block from `malloc` if there is no old one, and else moves the old one with `realloc`. The old block may be
anywhere among the live blocks. `Fmt/Grow.lean` proves the same code for `format!`, whose buffer is the first of the
live blocks.

## The walks

Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the result, 24 bytes; read only, `2` and
`3` the GOT slots of `malloc` and `realloc`. The cuts are `24`, no old block, and the calls' returns, `17` and `29`.
-/

namespace ProverAsm.Runtime.Spawn.GrowBytes

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Isa.RawVecInnerFinishGrow (code jumpTargets)

@[expose] public section

/-- A state with the known registers `regs`. -/
def cut (regs : List (Reg64 × Sym)) : SState :=
  { init [56, 24, 8, 8] regs [(gotLabel "malloc", 2), (gotLabel "realloc", 3)] with
    known := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "realloc"⟩], roRegions := [2, 3] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0), (.r15, .lit 1)]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [24] 0 (cut [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
sym_walk w24 := run code jumpTargets [] 24 (cut body)
sym_walk w17 := run code jumpTargets [] 17 (cut body)
sym_walk w29 := run code jumpTargets [] 29 (cut body)

@[expose] public section

/-- What the function writes of its caller's: the result. -/
abbrev wsL (m0 : MachineData) : List Blk := [(reg m0 .rdi, 24)]

/-- What it only reads: the GOT slots. -/
abbrev rsL [Kraken.Labels] : List Blk := [(gotAddr "malloc", 8), (gotAddr "realloc", 8)]

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m0 .rbx), (24, reg m0 .r14), (32, reg m0 .r15), (40, reg m0 .rbp), (48, (retOf m0).toBitVec)]

/-- **A state of the body** but for RSP, holding the blocks `L`, the new size in R14. -/
structure Mid [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (take R : List Blk) (m0 : MachineData) (σ : RtState)
    (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 take (Wr S (wsL m0) m0) R m0 σ L m
  rbp : reg m .rbp = frm 48 m0 + BitVec.ofNat 64 40
  rbx : reg m .rbx = reg m0 .rdi
  r14 : reg m .r14 = reg m0 .rcx
  r15 : reg m .r15 = 1#64
  r12 : reg m .r12 = reg m0 .r12
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (frm 48 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (p : BitVec 64) (cap n : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ((WordAt st.data.dmem (reg m0 .rdi) 8 1 ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 1 ∧ Host.refuses ∧
        ∃ σ', Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) (bufBlk p cap) (bufBlk p cap) m0 st.data) ∨
      (WordAt st.data.dmem (reg m0 .rdi) 8 0 ∧ ∃ σ' q, WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 q.toNat ∧
        Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) (bufBlk p cap) [(q, n)] m0 st.data ∧
        ∀ i < cap, st.data.dmem.get? (q + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i)))

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {take R L gv : List Blk} {m0 m m1 : MachineData}
  {ret : BitVec 64}

/-- **A walk's state.** -/
theorem cutM (hf : Fn rt S 48 σ0 take (wsL m0) rsL m0) (hB : Body rt σ0 take (Wr S (wsL m0) m0) R m0 σ L m)
    {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)) regs) :
    Match (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) (cut regs) m := by
  have g1 := hf.rs_word hB (r := (gotAddr "malloc", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot hf.ok (l := "malloc") (by simp [runtimeSyms])).1)
  have g2 := hf.rs_word hB (r := (gotAddr "realloc", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot hf.ok (l := "realloc") (by simp [runtimeSyms])).1)
  exact cut_match (sizes := [56, 24, 8, 8]) (labs := [(gotLabel "malloc", 2), (gotLabel "realloc", 3)]) (bounds := [])
    (aliases := []) (known := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "realloc"⟩]) (ro := [2, 3]) rfl
    ⟨rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, rfl, trivial⟩ trivial trivial
    ⟨⟨_, _, rfl, rfl, g1⟩, ⟨_, _, rfl, rfl, g2⟩, trivial⟩

/-- The body's registers. -/
theorem mid_regs (hM : Mid rt S σ0 take R m0 σ L m) (hsp : reg m .rsp = frm 48 m0 + BitVec.ofNat 64 8) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)) body :=
  ⟨hsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 40).symm, hM.rbx.trans (BitVec.add_zero _).symm, hM.r15, trivial⟩

omit [Host] in
/-- The places of the saved registers. -/
theorem saves_off {q : Nat × BitVec 64} (hq : q ∈ saves m0) : 16 ≤ q.1 ∧ q.1 + 8 ≤ 56 := by
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The state after a call** from the leaf `m` of a walk, which wrote the return address only. -/
theorem Mid.back {S' : Nat} {σ' : RtState} {tk L' : List Blk} {st : MachineData}
    (hf : Fn rt S 48 σ0 take (wsL m0) rsL m0) (hM : Mid rt S σ0 take R m0 σ L m) (hr : rspOf m = frm 48 m0)
    (hS : 48 + S' ≤ S) (e : Eff rt S' σ σ' NoG tk gv m st) (hL : L.Perm (tk ++ L')) : Mid rt S σ0 take R m0 σ' (gv ++ L') st where
  body := hf.back hM.body e hr hS hL fun _ h ↦ h.elim
  rbp := (e.post.1.1 .rbp rfl).trans hM.rbp
  rbx := (e.post.1.1 .rbx rfl).trans hM.rbx
  r14 := (e.post.1.1 .r14 rfl).trans hM.r14
  r15 := (e.post.1.1 .r15 rfl).trans hM.r15
  r12 := (e.post.1.1 .r12 rfl).trans hM.r12
  r13 := (e.post.1.1 .r13 rfl).trans hM.r13
  df := e.df
  saved := fun q hq ↦ by
    have := saves_off hq
    exact hf.call_frm hM.body e hr hS hL (by omega) (fun _ _ h ↦ h) (hM.saved q hq)

/-- **The return** from a leaf of a walk, which wrote the two words of the result. -/
theorem ret_leaf (hf : Fn rt S 48 σ0 take (wsL m0) rsL m0) (hR : σ0.live.Perm (take ++ R)) (hM : Mid rt S σ0 take R m0 σ L m)
    {st : MachineState} {Sy : SState} (hm : Match (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) Sy st.data)
    (hB : Body rt σ0 take (Wr S (wsL m0) m0) R m0 σ L st.data) (hL : L.Perm gv)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)))
    (h1 : Sy.reg .rsp = some (.ptr 0 56)) (h2 : Sy.reg .rbx = some (.load 0 16 8))
    (h3 : Sy.reg .r14 = some (.load 0 24 8)) (h4 : Sy.reg .r15 = some (.load 0 32 8))
    (h5 : Sy.reg .rbp = some (.load 0 40 8)) (h6 : Sy.reg .r12 = some (.reg .r12))
    (h7 : Sy.reg .r13 = some (.reg .r13)) {v0 v8 : Sym} (hw0 : ∀ i < 8, findWrite 1 (0 + i) Sy.mem = some (v0, i))
    (hw8 : ∀ i < 8, findWrite 1 (8 + i) Sy.mem = some (v8, i)) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 (v0.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)).toNat ∧
      WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 (v8.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)).toNat ∧
      Eff rt S σ0 σ (InRange (reg m0 .rdi) 24) take gv m0 st.data := by
  have ld : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) = q.2 := fun q hq ↦
    load_frm rfl (hM.saved q hq)
  have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 24) rfl (by decide) hw0
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 24) rfl (by decide) hw8
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  refine ⟨ret_pc rfl (hM.saved (48, (retOf m0).toBitVec) (by simp [saves])) hpc,
    ((hm.regs .rsp _ h1).trans (ptr_frm 56)).trans (frm_ret 48 m0), w0, w8,
    hf.eff hB hR hL (fun p hp ↦ inBlks_single.mp hp) (fun r hr ↦ ?_) (hm.df.trans hM.df)⟩
  cases r <;> first
    | (cases hr; done)
    | exact (hm.regs .rbx _ h2).trans (ld (16, reg m0 .rbx) (by simp [saves]))
    | exact (hm.regs .r14 _ h3).trans (ld (24, reg m0 .r14) (by simp [saves]))
    | exact (hm.regs .r15 _ h4).trans (ld (32, reg m0 .r15) (by simp [saves]))
    | exact (hm.regs .rbp _ h5).trans (ld (40, reg m0 .rbp) (by simp [saves]))
    | exact (hm.regs .r12 _ h6).trans hM.r12
    | exact (hm.regs .r13 _ h7).trans hM.r13

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {p : BitVec 64} {cap n : Nat} {R L : List Blk}
  {m0 : MachineData} {tr : Steps}

/-- **After the allocator**: RAX is `0`, the host refuses and the function holds the old block, or RAX is the new block with the old bytes.
The walks from the two calls' returns have the same leaves. -/
theorem after [Takes rt tr] (hp : NativeRustcX64.Placed code k)
    (hf : Fn rt S 48 σ0 (bufBlk p cap) (wsL m0) rsL m0) (hR : σ0.live.Perm (bufBlk p cap ++ R)) (hn : cap ≤ n)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 17) ∨ st.pc = Host.addrOf (k + 29))
    (hM : Mid rt S σ0 (bufBlk p cap) R m0 σ L st.data) (hsp : reg st.data .rsp = frm 48 m0 + BitVec.ofNat 64 8)
    (hc : (reg st.data .rax = 0 ∧ L.Perm (bufBlk p cap) ∧ Host.refuses) ∨ (reg st.data .rax ≠ 0 ∧ L.Perm [(reg st.data .rax, n)] ∧
      ∀ i < cap, st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) = m0.dmem.get? (p + BitVec.ofNat 64 i))) :
    Eventually tr (Goal rt S σ0 p cap n m0) st := by
  have hlim : LimIn ((frm 48 m0, 48) :: (wsL m0 ++ [])) [(1, 0, 24)] := ⟨⟨_, rfl, rfl⟩, trivial⟩
  have ok : ∀ {st' : MachineState}, reg st.data .rax ≠ 0 →
      WordAt st'.data.dmem (reg m0 .rdi) 8 0 → WordAt st'.data.dmem (reg m0 .rdi + 8#64) 8 (reg st.data .rax).toNat →
      SameOutside st.data.dmem st'.data.dmem (InLim (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) 0 st.data) [(1, 0, 24)]) →
      st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 →
      (∀ gv, L.Perm gv → Eff rt S σ0 σ (InRange (reg m0 .rdi) 24) (bufBlk p cap) gv m0 st'.data) →
      Goal rt S σ0 p cap n m0 st' := fun h0 w0 w8 hs h1 h2 e ↦ by
    obtain ⟨-, hL, hb⟩ := hc.resolve_left fun h ↦ h0 h.1
    refine ⟨h1, h2, .inr ⟨w0, σ, _, w8, e _ hL, fun i hi ↦ ?_⟩⟩
    have hm : (reg st.data .rax, n) ∈ L := hL.mem_iff.mpr (List.mem_singleton_self _)
    have hnw := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live hm)).2.1
    exact (hf.zone_keep (lim := [(1, 0, 24)]) (wins_nil (L := [])) hlim hs
      (hM.body.zone _ ⟨_, hm, inRange_at hnw (by omega)⟩) not_inBlks_nil).trans (hb i hi)
  have bad : ∀ {st' : MachineState}, reg st.data .rax = 0 → WordAt st'.data.dmem (reg m0 .rdi) 8 1 →
      WordAt st'.data.dmem (reg m0 .rdi + 8#64) 8 1 → st'.pc = retOf m0 → rspOf st'.data = rspOf m0 + 8#64 →
      (∀ gv, L.Perm gv → Eff rt S σ0 σ (InRange (reg m0 .rdi) 24) (bufBlk p cap) gv m0 st'.data) →
      Goal rt S σ0 p cap n m0 st' := fun h0 w0 w8 h1 h2 e ↦
    have h := hc.resolve_right fun h ↦ h.1 h0
    ⟨h1, h2, .inl ⟨w0, w8, h.2.2, σ, e _ h.2.1⟩⟩
  rcases hpc with hpc | hpc
  · refine hf.step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w17 ⟨trivial, trivial, trivial⟩ hpc
      (cutM hf hM.body (mid_regs hM hsp)) [(1, 0, 24)] hlim (by decide +kernel)
      ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
      dsimp only at hm hcd hpc'
    · obtain ⟨h1, h2, w0, w8, -⟩ := ret_leaf hf hR hM hm hB (List.Perm.refl _) hpc' rfl rfl rfl rfl rfl rfl rfl
        (v0 := .lit 0) (v8 := .reg .rax) (by decide +kernel) (by decide +kernel)
      exact .done _ (ok (fun h ↦ of_decide_eq_false (eq64.symm.trans (not_true hcd.1)) (and64.trans h)) w0 w8 hs h1 h2
        fun gv hL ↦ (ret_leaf hf hR hM hm hB hL hpc' rfl rfl rfl rfl rfl rfl rfl
          (v0 := .lit 0) (v8 := .reg .rax) (by decide +kernel) (by decide +kernel)).2.2.2.2)
    · obtain ⟨h1, h2, w0, w8, -⟩ := ret_leaf hf hR hM hm hB (List.Perm.refl _) hpc' rfl rfl rfl rfl rfl rfl rfl
        (v0 := .lit 1) (v8 := .lit 1) (by decide +kernel) (by decide +kernel)
      exact .done _ (bad (and64.symm.trans (of_decide_eq_true (eq64.symm.trans (not_false hcd.1)))) w0 w8 h1 h2
        fun gv hL ↦ (ret_leaf hf hR hM hm hB hL hpc' rfl rfl rfl rfl rfl rfl rfl
          (v0 := .lit 1) (v8 := .lit 1) (by decide +kernel) (by decide +kernel)).2.2.2.2)
  · refine hf.step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w29 ⟨trivial, trivial, trivial⟩ hpc
      (cutM hf hM.body (mid_regs hM hsp)) [(1, 0, 24)] hlim (by decide +kernel)
      ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
      dsimp only at hm hcd hpc'
    · obtain ⟨h1, h2, w0, w8, -⟩ := ret_leaf hf hR hM hm hB (List.Perm.refl _) hpc' rfl rfl rfl rfl rfl rfl rfl
        (v0 := .lit 0) (v8 := .reg .rax) (by decide +kernel) (by decide +kernel)
      exact .done _ (ok (fun h ↦ of_decide_eq_false (eq64.symm.trans (not_true hcd.1)) (and64.trans h)) w0 w8 hs h1 h2
        fun gv hL ↦ (ret_leaf hf hR hM hm hB hL hpc' rfl rfl rfl rfl rfl rfl rfl
          (v0 := .lit 0) (v8 := .reg .rax) (by decide +kernel) (by decide +kernel)).2.2.2.2)
    · obtain ⟨h1, h2, w0, w8, -⟩ := ret_leaf hf hR hM hm hB (List.Perm.refl _) hpc' rfl rfl rfl rfl rfl rfl rfl
        (v0 := .lit 1) (v8 := .lit 1) (by decide +kernel) (by decide +kernel)
      exact .done _ (bad (and64.symm.trans (of_decide_eq_true (eq64.symm.trans (not_false hcd.1)))) w0 w8 h1 h2
        fun gv hL ↦ (ret_leaf hf hR hM hm hB hL hpc' rfl rfl rfl rfl rfl rfl rfl
          (v0 := .lit 1) (v8 := .lit 1) (by decide +kernel) (by decide +kernel)).2.2.2.2)
where
  /-- A condition `not c` that holds. -/
  not_true {E : Env} {c : SBool} (h : (SBool.not c).eval E = true) : c.eval E = false := by
    simpa only [SBool.eval, Bool.not_eq_true'] using h
  /-- A condition `not c` that fails. -/
  not_false {E : Env} {c : SBool} (h : (SBool.not c).eval E = false) : c.eval E = true := by
    simpa only [SBool.eval, Bool.not_eq_false'] using h

/-- **No old block**: the call of `malloc`. -/
theorem back24 [Takes rt tr] (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0)
    (hf : Fn rt S 48 σ0 (bufBlk p 0) (wsL m0) rsL m0) (hS : 48 + S0 ≤ S) (hR : σ0.live.Perm (bufBlk p 0 ++ R))
    (hn : (reg m0 .rcx).toNat = n) (h0 : 0 < n) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 24))
    (hM : Mid rt S σ0 (bufBlk p 0) R m0 σ0 (bufBlk p 0) st.data)
    (hsp : reg st.data .rsp = frm 48 m0 + BitVec.ofNat 64 8) : Eventually tr (Goal rt S σ0 p 0 n m0) st := by
  have hlim : LimIn ((frm 48 m0, 48) :: (wsL m0 ++ [])) [(0, 0, 8), (1, 0, 24)] :=
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 29)).toBitVec) hp hM.body wins_nil w24
    ⟨trivial, rfl, trivial⟩ hpc (cutM hf hM.body (mid_regs hM hsp)) [(0, 0, 8), (1, 0, 24)] hlim (by decide +kernel)
    ⟨fun st' hh _ _ ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc'
  · -- A size of `0`: excluded.
    have h : (reg st.data .r14).toNat = 0 :=
      congrArg BitVec.toNat (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hcd.1)))
    rw [hM.r14, hn] at h
    omega
  have hrsp : rspOf st'.data = frm 48 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : (reg st'.data .rdi).toNat = n :=
    (congrArg BitVec.toNat ((hm.regs .rdi (.reg .r14) rfl).trans hM.r14)).trans hn
  have hd := hm.df.trans hM.df
  have hM' : Mid rt S σ0 (bufBlk p 0) R m0 σ0 (bufBlk p 0) st'.data := by
    refine ⟨hB, (hm.regs .rbp (.ptr 0 40) rfl).trans (ptr_frm 40), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
      (hm.regs .r14 (.reg .r14) rfl).trans hM.r14, hm.regs .r15 (.lit 1) rfl, (hm.regs .r12 (.reg .r12) rfl).trans hM.r12,
      (hm.regs .r13 (.reg .r13) rfl).trans hM.r13, hd, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2⟩ := saves_off hq
    refine hf.keep hM.body wins_nil hlim hs (List.all_eq_true.mpr fun x hx ↦ ?_) (by omega) (hM.saved q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Nat.ble_eq_true_of_le (Nat.le_trans (by decide) h1)
    · rfl
  have hok := hf.callOk hB hrsp hS (by decide) hd (tk := []) (L' := bufBlk p 0) (List.Perm.refl _)
  refine Eventually.bindR (lib_apply rt (hmal σ0) hpc'.1 ⟨hok.1.1, by rw [hrdi]; exact h0, (by call_rule hd)⟩)
    fun st2 ⟨h1, h2, ⟨σ1, ha⟩, h4⟩ ↦ ?_
  rw [hrdi] at ha
  have hM2 := hM'.back hf hrsp hS (Eff.of_allocated ha h4) (L' := bufBlk p 0) (List.Perm.refl _)
  refine after hp hf hR (Nat.zero_le _) (.inr (h1.trans hpc'.2)) hM2 (h2.trans (by rw [hrsp])) ?_
  by_cases h : reg st2.data .rax = 0
  · rw [ite_eq_left h]
    exact .inl ⟨h, List.Perm.refl _, cause_of_null ha.2.1 h⟩
  · rw [ite_eq_right h]
    exact .inr ⟨h, List.Perm.refl _, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- **`finish_grow` meets its contract**, with 48 bytes of stack besides the allocator's `S0`. -/
theorem grow_bytes_spec [Takes rt tr] (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : 48 + S0 ≤ S) : GrowBytesSpecR tr rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4, h5, h6⟩
  rw [show Kraken.label! growBytesLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  show Eventually tr (Goal rt S σ0 (reg m0 .rdx) (reg m0 .rsi).toNat (reg m0 .rcx).toNat m0) _
  generalize hq : reg m0 .rdx = p at h1 h3 ⊢
  generalize hc : (reg m0 .rsi).toNat = cap at h1 h3 h4 ⊢
  generalize hn : (reg m0 .rcx).toNat = n at h4 h5 h6 ⊢
  obtain ⟨R, hR⟩ := h1.2.1
  obtain ⟨-, g2, g3⟩ := got_slot h1 (l := "malloc") (by simp [runtimeSyms])
  obtain ⟨-, g5, g6⟩ := got_slot h1 (l := "realloc") (by simp [runtimeSyms])
  have hf : Fn rt S 48 σ0 (bufBlk p cap) (wsL m0) rsL m0 :=
    { ok := h1, hF := by omega, wsA := List.pairwise_singleton _ _
      ws := fun w hw ↦ by
        rw [List.mem_singleton] at hw
        subst hw
        exact ⟨h2, Nat.zero_lt_succ _, h3⟩
      rs := fun r hr ↦ by
        simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨g2, Nat.zero_lt_succ _, g3⟩
        · exact ⟨g5, Nat.zero_lt_succ _, g6⟩
      wr := fun w hw r hr ↦ by
        rw [List.mem_singleton] at hw
        subst hw
        simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact apart_got h2 (Nat.zero_lt_succ _) g2 (by simp [runtimeSyms])
        · exact apart_got h2 (Nat.zero_lt_succ _) g5 (by simp [runtimeSyms]) }
  have hB0 : Body rt σ0 (bufBlk p cap) (Wr S (wsL m0) m0) R m0 σ0 (bufBlk p cap) m0 := Body.start hf.pre hR
  have hlim : LimIn ((frm 48 m0, 48) :: (wsL m0 ++ [])) [(0, 0, 48), (1, 0, 24)] :=
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
  have key : ∀ {st' : MachineState} {Sy : SState},
      Match (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec m0) Sy st'.data →
      Body rt σ0 (bufBlk p cap) (Wr S (wsL m0) m0) R m0 σ0 (bufBlk p cap) st'.data →
      SameOutside m0.dmem st'.data.dmem (InLim (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec m0)
        [(0, 0, 48), (1, 0, 24)]) →
      Sy.reg .rbp = some (.ptr 0 40) → Sy.reg .rbx = some (.ptr 1 0) → Sy.reg .r14 = some (.reg .rcx) →
      Sy.reg .r15 = some (.lit 1) → Sy.reg .r12 = some (.reg .r12) → Sy.reg .r13 = some (.reg .r13) →
      (∀ i < 8, findWrite 0 (16 + i) Sy.mem = some (.reg .rbx, i)) →
      (∀ i < 8, findWrite 0 (24 + i) Sy.mem = some (.reg .r14, i)) →
      (∀ i < 8, findWrite 0 (32 + i) Sy.mem = some (.reg .r15, i)) →
      (∀ i < 8, findWrite 0 (40 + i) Sy.mem = some (.reg .rbp, i)) →
      Mid rt S σ0 (bufBlk p cap) R m0 σ0 (bufBlk p cap) st'.data := by
    intro st' Sy hm hB hs r1 r2 r3 r4 r5 r6 p1 p2 p3 p4
    have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 56 → (∀ i < 8, findWrite 0 (o + i) Sy.mem = some (.reg r, i)) →
        WordAt st'.data.dmem (frm 48 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
      word_written hm (r := 0) (b := frm 48 m0) (sz := 56) rfl ho (v := .reg r) hw
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    refine ⟨hB, (hm.regs _ _ r1).trans (ptr_frm 40), (hm.regs _ _ r2).trans (BitVec.add_zero _), hm.regs _ _ r3,
      hm.regs _ _ r4, hm.regs _ _ r5, hm.regs _ _ r6, hm.df.trans h1.1.2.1, fun q hq ↦ ?_⟩
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pushed 16 .rbx (by decide) p1
    · exact pushed 24 .r14 (by decide) p2
    · exact pushed 32 .r15 (by decide) p3
    · exact pushed 40 .rbp (by decide) p4
    · exact hf.keep hB0 wins_nil hlim hs rfl (Nat.le_refl _) hf.ret_word
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 17)).toBitVec) hp hB0 wins_nil wEntry
    ⟨trivial, trivial, rfl, trivial⟩ rfl
    (cutM hf hB0 (regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
      ⟨((ptr_frm 48).trans (frm_top 48 m0)).symm, (BitVec.add_zero _).symm, trivial⟩)
    [(0, 0, 48), (1, 0, 24)] hlim (by decide +kernel)
    ⟨fun st' hh _ _ ↦ ?_, fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc'
  · -- A size of `2 ^ 63` or more: excluded.
    have h : (SBool.msb .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx))).eval
        (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec m0) = true := hcd.1
    rw [ProverAsm.Runtime.X64.Fmt.Grow.msb_and_self] at h
    have h : 2 ^ 63 ≤ (reg m0 .rcx).toNat := of_decide_eq_true h
    omega
  · -- No old block.
    have h : (reg m0 .rsi).toNat = 0 :=
      congrArg BitVec.toNat (and64.symm.trans (of_decide_eq_true (eq64.symm.trans hcd.1)))
    have hM := key hm hB hs rfl rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    obtain rfl : cap = 0 := hc.symm.trans h
    exact back24 hp hmal hf hS hR hn h5 hpc' hM ((hm.regs .rsp (.ptr 0 8) rfl).trans (ptr_frm 8))
  · -- `realloc`.
    have hM := key hm hB hs rfl rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval
        (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) (Host.addrOf (k + 17)).toBitVec m0) = false := hcd.1
    have h0 : cap ≠ 0 := fun h ↦ of_decide_eq_false (eq64.symm.trans hz)
      (and64.trans (show reg m0 .rsi = 0 from BitVec.eq_of_toNat_eq (hc.trans h)))
    have hb : bufBlk p cap = [(p, cap)] := ite_eq_right h0
    have hL : (p, cap) ∈ bufBlk p cap := by rw [hb]; exact List.mem_singleton_self _
    have hl : (p, cap) ∈ σ0.live := hR.mem_iff.mpr (List.mem_append_left _ hL)
    have hnw := (hf.pre.2.2.1.2.2 _ hl).2.1
    have hrsp : rspOf st'.data = frm 48 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
    have hrdi : reg st'.data .rdi = p := (hm.regs .rdi (.reg .rdx) rfl).trans hq
    have hrsi : (reg st'.data .rsi).toNat = n := (congrArg BitVec.toNat (hm.regs .rsi (.reg .rcx) rfl)).trans hn
    have hpm : (bufBlk p cap).Perm ([(p, cap)] ++ []) := .of_eq hb
    have hok := hf.callOk hB hrsp hS (by decide) hM.df (tk := bufBlk p cap) (L' := []) (.of_eq (List.append_nil _).symm)
    have hcb := hB.blk hf.pre hf.take_off hrsp hS hL
    refine Eventually.bindR (lib_apply rt (hre σ0 cap) hpc'.1 (by
      refine ⟨hok.1.1, ?_, ?_, ?_, ?_, by rw [hrsi]; exact h5, (by call_rule hM.df)⟩ <;> rw [hrdi]
      · exact hl
      · exact hcb.1
      · exact hnw
      · exact fun i hi ↦ (hcb.2.2 i hi).2)) fun st2 ⟨e1, e2, ⟨σ1, e3, e4⟩, e5⟩ ↦ ?_
    rw [hrdi, hrsi] at e3
    have e : Eff rt S0 σ0 σ1 NoG [(p, cap)] [if reg st2.data .rax = 0 then (p, cap) else (reg st2.data .rax, n)]
        st'.data st2.data := Eff.of_realloc e4 e5 (e3.imp id fun ⟨f1, f2, f3, _, _, f4⟩ ↦ ⟨f1, f2, f3, f4⟩)
    have hM2 := hM.back hf hrsp hS e (L' := []) hpm
    refine after hp hf hR h4 (.inl (e1.trans hpc'.2)) hM2 (e2.trans (by rw [hrsp])) ?_
    by_cases h : reg st2.data .rax = 0
    · rw [ite_eq_left h]
      exact .inl ⟨h, .of_eq hb.symm, (e3.resolve_right fun h' ↦ h'.1 h).2.2.2⟩
    · rw [ite_eq_right h]
      refine .inr ⟨h, List.Perm.refl _, fun i hi ↦ ?_⟩
      obtain ⟨-, -, -, -, hby, -⟩ := e3.resolve_left fun h' ↦ h h'.1
      rw [hby i (by simp [NativeRustcX64.bytesOf]; omega)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hcb.1 i hi)
      rw [hx, Option.getD_some, ← hx]
      exact hf.zone_keep (lim := [(0, 0, 48), (1, 0, 24)]) (wins_nil (L := [])) hlim hs
        (.inr (.inr ⟨_, hL, inRange_at hnw hi⟩)) not_inBlks_nil

#guard_axioms grow_bytes_spec

end

end

end ProverAsm.Runtime.Spawn.GrowBytes
