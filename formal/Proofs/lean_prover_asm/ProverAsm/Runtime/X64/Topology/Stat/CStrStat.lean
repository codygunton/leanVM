module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Io
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStrStat
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CStrStat
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `run_with_cstr_allocating::<FileAttr>` meets its contract

It copies the path with `CString::new`, calls `try_statx`, and `stat64` where the kernel does not have `statx`, and
frees the copy, a block of at least 385 bytes: `free` is always its last call.

## The walks

The frame is 256 bytes: the result of `try_statx` or `stat64`'s buffer at `8`, the result of `CString::new` at `192`.
The copy's first byte is a region, which the code clears before `free`. The cuts are the calls' returns: `10`, `28`,
`57`, `84`.
-/

namespace ProverAsm.Runtime.Topo.Stat.CStrStat

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn frm Wr ptr_frm frm_top wins_nil wins_one)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.CStrStat (code jumpTargets)

@[expose] public section

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 248), (.rbx, .ptr 1 0)]

/-- With the copy. -/
def bodyC : List (Reg64 × Sym) := body ++ [(.r14, .ptr 4 0)]

/-- `CString::new`'s result: the copy, or the error. -/
def okK : List Write := [⟨0, 192, 8, .lit 18446744073709551615⟩, ⟨0, 200, 8, .var 1⟩, ⟨0, 208, 8, .var 2⟩]
@[inherit_doc okK]
def errK : List Write := [⟨0, 192, 8, .var 2⟩, ⟨0, 200, 8, .var 1⟩]

/-- `try_statx`'s tag `t`, and its error. -/
def tagK (t : Nat) : List Write := [⟨0, 8, 8, .lit t⟩]
@[inherit_doc tagK]
def tagE : List Write := [⟨0, 8, 8, .lit 2⟩, ⟨0, 16, 8, .var 1⟩]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (stS 256 [176] [] [(.rsp, .ptr 0 256), (.rdi, .ptr 1 0)])
sym_walk w10 := run code jumpTargets [] 10 (stS 256 [176] [] body [] okK)
sym_walk w10e := run code jumpTargets [20] 10 (stS 256 [176] [] body [] errK)
sym_walk w28n := run code jumpTargets [] 28 (stS 256 [176] [1] bodyC [] (tagK 18446744073709551615))
sym_walk w28a := run code jumpTargets [] 28 (stS 256 [176] [1] bodyC [] (tagK 1))
sym_walk w28e := run code jumpTargets [] 28 (stS 256 [176] [1] bodyC [] tagE)
sym_walk w57 := run code jumpTargets [] 57 (stS 256 [176] [1] bodyC)
sym_walk w84 := run code jumpTargets [] 84 (stS 256 [176] [1] (bodyC ++ [(.rax, .ptr 18 0)]) [] [] true)

@[expose] public section

/-- The result. -/
abbrev ou (m0 : MachineData) : Option Blk := some (reg m0 .rdi, 176)

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 224), (.r14, 232), (.r15, 240), (.rbp, 248)]
@[inherit_doc pu]
def cs : List Reg64 := [.r12, .r13]

/-- The number of bytes of the path. -/
abbrev len (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- The copy's block. -/
abbrev blk (m0 : MachineData) (q : BitVec 64) : List Blk := [(q, len m0 + 1)]

/-- What the registers hold through the body, and with the copy. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbp, frm 256 m0 + BitVec.ofNat 64 248), (.rbx, reg m0 .rdi)]
@[inherit_doc kr0]
def krc (m0 : MachineData) (q : BitVec 64) : List (Reg64 × BitVec 64) :=
  [(.r14, q), (.r15, BitVec.ofNat 64 (len m0 + 1))]

/-- **A state of the body.** -/
abbrev M [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (L : List Blk) (kr : List (Reg64 × BitVec 64)) (m : MachineData) : Prop :=
  Md rt S 256 σ0 [] (wsF (ou m0)) σ0.live m0 pu cs d σ L (kr0 m0 ++ kr) m

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ AttrPost rt S σ0 m0 st.data) ∨ TopoStop st

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}
  {L : List Blk} {kr : List (Reg64 × BitVec 64)} {ret a b q : BitVec 64} {win : Option Blk} {e : Option (BitVec 64)}

theorem outs (h : AttrPre rt S σ0 tb m0) : ∀ o ∈ ou m0, OutN σ0 S tb m0 o.1 o.2 := fun o ho ↦ by
  cases ho
  exact h.2.1

theorem fn_ok (h : AttrPre rt S σ0 tb m0) (hS : 256 ≤ S) : Fn rt S 256 σ0 [] (wsF (ou m0)) rsI m0 :=
  io_fn h.1 (fun o ho ↦ ⟨outs h o ho, by cases ho; exact Nat.zero_lt_succ _⟩) hS

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ L kr m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (EI 256 (ou m0) win e m0 a b ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 248).symm, hM.kr.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- With the copy. -/
theorem bodyC_ok (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) m) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (EI 256 (ou m0) (some (q, 1)) e m0 a b ret m)) bodyC :=
  allOf_append (body_ok hM) ⟨hM.kr.2.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- The copy's first byte. -/
theorem win_ok (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ (blk m0 q) m) : Wins (blk m0 q) [(q, 1)] := by
  have hL : (q, len m0 + 1) ∈ blk m0 q := List.mem_singleton_self _
  have hnw := (hB.at_.2.1.2.2 _ (hB.mem_live hL)).2.1
  refine wins_one ?_ (by decide) fun i hi ↦ ⟨_, hL, inRange_at hnw (by omega)⟩
  unfold NoWrap at hnw ⊢
  omega

/-- `OS_FUNCTIONS` is mapped. -/
theorem os_map (h : AttrPre rt S σ0 tb m0) (hM : M rt S σ0 m0 8 σ L kr m) : Mapped m.dmem osF 8 :=
  fun i hi ↦ hM.body.kept _ (not_zone (io_ws h.1).1.1 (fun _ _ ↦ not_inBlks_nil) i hi) ((io_ws h.1).1.1.1 i hi)

/-- The result's words through a stretch that leaves the function's own. -/
theorem attr_keep {d d' : DataMem} (h : Fn rt S 256 σ0 [] (wsF (ou m0)) rsI m0)
    (hk : ∀ (a : BitVec 64) (n v : Nat), (∀ i < n, InBlks (wsF (ou m0)) (a + BitVec.ofNat 64 i)) → WordAt d a n v →
      WordAt d' a n v) (hr : AttrRes d (reg m0 .rdi)) : AttrRes d' (reg m0 .rdi) := by
  have hnw := (h.ws _ List.mem_cons_self).1.1.2.1
  have h0 : ∀ i < 8, InBlks (wsF (ou m0)) (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, List.mem_cons_self, inRange_at hnw (by simp only; omega)⟩
  have h8 : ∀ i < 8, InBlks (wsF (ou m0)) (reg m0 .rdi + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact ⟨_, List.mem_cons_self, inRange_at hnw (by simp only; omega)⟩
  have hos : ∀ i < 8, InBlks (wsF (ou m0)) (osF + BitVec.ofNat 64 i) := fun i hi ↦
    io_ws_in (.inl (inRange_at (h.ws (osF, 8) (by simp)).1.1.2.1 hi))
  rcases hr with hr | hr | ⟨hr, v, hv, hr8⟩
  · exact .inl (hk _ _ _ h0 hr)
  · exact .inr (.inl (hk _ _ _ h0 hr))
  · exact .inr (.inr ⟨hk _ _ _ h0 hr, v, hv.imp (fun hv ↦ ⟨hv.1, hk _ _ _ hos hv.2⟩) id, hk _ _ _ h8 hr8⟩)

omit [Kraken.Labels] in
/-- The count as a register's value. -/
theorem len_val (hn : len m0 + 1 < 2 ^ 63) : (BitVec.ofNat 64 (len m0 + 1)).toNat = len m0 + 1 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The copy is never of capacity `0`. -/
theorem no_zero (hn : len m0 + 1 < 2 ^ 63) (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) m) : reg m .r15 ≠ 0#64 :=
  fun h0 ↦ by
    have h1 := congrArg BitVec.toNat (hM.kr.2.2.2.1.symm.trans h0)
    rw [len_val hn] at h1
    exact Nat.succ_ne_zero _ h1

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m : MachineData} {L : List Blk}
  {kr : List (Reg64 × BitVec 64)} {ret a b c q : BitVec 64} {win : Option Blk} {e : Option (BitVec 64)}
  {st : MachineState}

/-- What a walk writes with the copy. -/
theorem lim_ok : LimIn ((frm 256 m0, 256) :: (wsF (ou m0) ++ [(q, 1)]))
    [(0, 0, 8), (1, 0, 176), (2, 0, 8), (4, 0, 1)] :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩

/-- **The end**: the copy freed, the result written. -/
theorem fin (hfree : FreeSpec rt S0) (h : AttrPre rt S σ0 tb m0) (hS : 256 + S0 ≤ S)
    (hM : M rt S σ0 m0 8 σ (blk m0 q) kr m) (hw : Wins (blk m0 q) win.toList) {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (EI 256 (ou m0) win e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ (blk m0 q) st.data)
    (hs : SameOutside m.dmem st.data.dmem (InLim (EL 256 (ou m0) win m0 a b ret m) lim))
    (hl : LimIn ((frm 256 m0, 256) :: (wsF (ou m0) ++ win.toList)) lim) (ho : Spawn.limLow 256 lim = true)
    (hd : Sy.reg .rsp = some (.ptr 0 256)) (hpo : HashSet.poppedOk pu Sy = true) (hc : HashSet.keepsAll cs Sy = true)
    (hpc : st.pc = Int64.ofBitVec (Kraken.label! "free").toBitVec) (hdi : reg st.data .rdi = q)
    (hr : AttrRes st.data.dmem (reg m0 .rdi)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h (show 256 ≤ S by omega)
  obtain ⟨g1, g2, g3, g4⟩ := hM.tail hf hw hm hs hl ho hd hpo hc (by decide +kernel)
  exact (free_tail hfree hf hB (.refl _) (by omega) g1 g2 g3 g4 (hpc.trans (Int64.ofBitVec_toBitVec _)) hdi
    (G' := fun p ↦ InRange (reg m0 .rdi) 176 p ∨ IoG p) fun p hp ↦ ws_out hp).mono
    fun st2 ⟨k1, k2, ⟨σ1, ef⟩, hk⟩ ↦ .inl ⟨k1, k2, σ1, ef, attr_keep hf hk hr⟩

/-- **After `__errno_location`.** -/
theorem from84 (hp : NativeRustcX64.Placed code k) (hfree : FreeSpec rt S0) (h : AttrPre rt S σ0 tb m0) (hS : 256 + S0 ≤ S)
    (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 84))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) st.data) (hax : reg st.data .rax = c)
    (hc : ErrCell σ0 [] m0 [(q, 1)] st.data c) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h (show 256 ≤ S by omega)
  have hw := win_ok hM.body
  refine walkI h.1 hf hp hM.body (some (q, 1)) hw (some c) (fun x hx ↦ by cases hx; exact hc) 0 0 0 w84 hpc rfl
    (allOf_append (bodyC_ok hM) ⟨hax.trans (BitVec.add_zero _).symm, trivial⟩) trivial trivial
    [(0, 0, 8), (1, 0, 176), (2, 0, 8), (4, 0, 1)] lim_ok (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · exact fin (win := some (q, 1)) hfree h hS hM hw hm hB hs lim_ok rfl rfl (by decide +kernel) (by decide +kernel) hpc'
      ((hm.regs .rdi (.ptr 4 0) rfl).trans (BitVec.add_zero _)) (.inr (.inr
      ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), _,
        .inl ⟨os_code, os_word hm (r := 2) rfl (os_map h hM) (.inl (by decide +kernel))⟩,
        out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (errOf 18) (by decide +kernel)⟩))
  · exact absurd (z15_t (of_not_f (cond_of hcd (by decide +kernel)))) (no_zero hn hM)
  · exact fin (win := some (q, 1)) hfree h hS hM hw hm hB hs lim_ok rfl rfl (by decide +kernel) (by decide +kernel) hpc'
      ((hm.regs .rdi (.ptr 4 0) rfl).trans (BitVec.add_zero _)) (.inr (.inr
      ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), _,
        .inl ⟨os_code, os_word hm (r := 2) rfl (os_map h hM)
          (.inr ⟨by decide +kernel, cond_of hcd (by decide +kernel)⟩)⟩,
        out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (errOf 18) (by decide +kernel)⟩))
  · exact absurd (z15_t (of_not_f (cond_of hcd (by decide +kernel)))) (no_zero hn hM)

/-- The body's registers at a call's leaf, with the copy. -/
theorem call_leaf (hf : Fn rt S 256 σ0 [] (wsF (ou m0)) rsI m0)
    (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) m) (hw : Wins (blk m0 q) [(q, 1)]) {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (EI 256 (ou m0) (some (q, 1)) e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ (blk m0 q) st.data)
    (hs : SameOutside m.dmem st.data.dmem (InLim (EL 256 (ou m0) (some (q, 1)) m0 a b ret m) lim))
    (hl : LimIn ((frm 256 m0, 256) :: (wsF (ou m0) ++ [(q, 1)])) lim) (ho : Spawn.limLow 224 lim = true)
    (h1 : Sy.reg .rsp = some (.ptr 0 0)) (h2 : Sy.reg .rbp = some (.ptr 0 248)) (h3 : Sy.reg .rbx = some (.ptr 1 0))
    (h4 : Sy.reg .r14 = some (.ptr 4 0)) (h5 : Sy.reg .r15 = some (.reg .r15)) (hc : HashSet.keepsAll cs Sy = true) :
    M rt S σ0 m0 0 σ (blk m0 q) (krc m0 q) st.data :=
  hM.leaf hf hw hm hB hs hl (b := 224) ho rfl h1 hc ⟨(hm.regs .rbp _ h2).trans (ptr_frm 248),
    (hm.regs .rbx _ h3).trans (BitVec.add_zero _), (hm.regs .r14 _ h4).trans (BitVec.add_zero _),
    (hm.regs .r15 _ h5).trans hM.kr.2.2.2.1, trivial⟩

/-- **After `stat64`.** -/
theorem from57 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hfree : FreeSpec rt S0)
    (h : AttrPre rt S σ0 tb m0) (hS : 256 + S0 ≤ S) (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 57))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h (show 256 ≤ S by omega)
  have hw := win_ok hM.body
  refine walkI h.1 hf hp hM.body (some (q, 1)) hw none (fun _ hx ↦ nomatch hx) 0 0 84 w57 hpc rfl (bodyC_ok hM) trivial
    trivial [(0, 0, 8), (1, 0, 176), (2, 0, 8), (4, 0, 1)] lim_ok (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · have hM1 := call_leaf hf hM hw hm hB hs lim_ok rfl rfl rfl rfl rfl rfl (by decide +kernel)
    exact Eventually.bind (hM1.errno herr hf hpc'.1 hS (by decide) hw (b := 224) rfl rfl rfl)
      fun st2 ⟨h1, h2, h3, h4⟩ ↦ from84 hp hfree h hS hn (h1.trans hpc'.2) h2 h3 h4
  · exact absurd (z15_t (cond_of hcd (by decide +kernel))) (no_zero hn hM)
  · exact fin (win := some (q, 1)) hfree h hS hM hw hm hB hs lim_ok rfl rfl (by decide +kernel) (by decide +kernel) hpc'
      ((hm.regs .rdi (.ptr 4 0) rfl).trans (BitVec.add_zero _))
      (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)))

/-- The copy ends in a zero byte. -/
def Zb (m0 : MachineData) (q : BitVec 64) (d : DataMem) : Prop := d.get? (q + BitVec.ofNat 64 (len m0)) = some 0

/-- The zero byte through a walk that does not write it. -/
theorem zb_walk (hf : Fn rt S 256 σ0 [] (wsF (ou m0)) rsI m0)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ (blk m0 q) m) (hbig : 384 ≤ len m0)
    (hw : Wins (blk m0 q) win.toList) (hwin : ∀ w ∈ win, w = (q, 1)) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside m.dmem st.data.dmem (InLim (EL 256 (ou m0) win m0 a b ret m) lim))
    (hl : LimIn ((frm 256 m0, 256) :: (wsF (ou m0) ++ win.toList)) lim) (hz : Zb m0 q m.dmem) :
    Zb m0 q st.data.dmem := by
  have hL : (q, len m0 + 1) ∈ blk m0 q := List.mem_singleton_self _
  obtain ⟨-, hnw, -, h63, -⟩ := hB.at_.2.1.2.2 _ (hB.mem_live hL)
  simp only at hnw h63
  refine (hf.zone_keep hw hl hs (hB.zone _ ⟨_, hL, inRange_at hnw (Nat.lt_succ_self _)⟩) fun hp ↦ ?_).trans hz
  obtain ⟨w, hm, hp⟩ := hp
  rw [hwin w (Option.mem_toList.mp hm)] at hp
  have hp : (q + BitVec.ofNat 64 (len m0) - q).toNat < 1 := hp
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hp
  omega

/-- The copy as a string at a call. -/
theorem cstr_ok (hf : Fn rt S 256 σ0 [] (wsF (ou m0)) rsI m0) (hM : M rt S σ0 m0 0 σ (blk m0 q) kr m)
    (hS : 256 + S0 ≤ S) (hz : Zb m0 q m.dmem) : CStrAt σ S0 m q :=
  ⟨len m0, hM.body.blk hf.pre hf.take_off (hM.rsp.trans (BitVec.add_zero _)) hS (List.mem_singleton_self _), hz⟩

/-- `try_statx`'s result in the frame. -/
def Got [Kraken.Labels] (m0 : MachineData) (d : DataMem) : Prop :=
  WordAt d (frm 256 m0 + BitVec.ofNat 64 8) 8 (2 ^ 64 - 1) ∨ WordAt d (frm 256 m0 + BitVec.ofNat 64 8) 8 1 ∨
    (WordAt d (frm 256 m0 + BitVec.ofNat 64 8) 8 2 ∧
      ∃ v, OsErr d v ∧ WordAt d (frm 256 m0 + BitVec.ofNat 64 16) 8 v.toNat)

/-- A block's byte through a callee that writes the frame and the statics. -/
theorem zb_call {G : BitVec 64 → Prop} {σ' : RtState} {m1 m2 : MachineData}
    (hf : Fn rt S 256 σ0 [] (wsF (ou m0)) rsI m0) (hM : M rt S σ0 m0 0 σ (blk m0 q) kr m1)
    (ef : Eff rt S0 σ σ' G [] [] m1 m2) (hS : 256 + S0 ≤ S) (hG : ∀ p, G p → Wr S (wsF (ou m0)) m0 p)
    (hz : Zb m0 q m1.dmem) : Zb m0 q m2.dmem := by
  have hL : (q, len m0 + 1) ∈ blk m0 q := List.mem_singleton_self _
  have hnw := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live hL)).2.1
  have hin : InBlks (blk m0 q) (q + BitVec.ofNat 64 (len m0)) := ⟨_, hL, inRange_at hnw (Nat.lt_succ_self _)⟩
  have hzn := hM.body.zone _ hin
  refine (ef.post.2.2.2.1 _ fun hp ↦ ?_).trans hz
  rcases hp with hp | hp | (hp | hp) | hp
  · exact (hM.body.blk_byte hin).2 hp
  · exact (hf.wrOk.1 _ (.inl (hf.call_scr (hM.rsp.trans (BitVec.add_zero _)) hS hp).1)).2 hzn
  · exact (hf.wrOk.1 _ (hG _ hp)).2 hzn
  · exact not_inBlks_nil hp
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hM.body.blk_byte hin).1 hp

/-- **After `try_statx`.** -/
theorem from28 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hst : Stat64Spec rt S0)
    (hfree : FreeSpec rt S0) (h : AttrPre rt S σ0 tb m0) (hbig : 384 ≤ len m0) (hS : 256 + S0 ≤ S)
    (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 28))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) (krc m0 q) st.data) (hz : Zb m0 q st.data.dmem) (hr : Got m0 st.data.dmem) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h (show 256 ≤ S by omega)
  have hw := win_ok hM.body
  rcases hr with hr | hr | ⟨hr, v, hv, hr8⟩
  · -- The kernel does not have `statx`.
    refine walkI h.1 hf hp hM.body (some (q, 1)) hw none (fun _ hx ↦ nomatch hx) 0 0 57 w28n hpc rfl (bodyC_ok hM)
      trivial ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(0, 0, 192)]
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have hM1 := call_leaf hf hM hw hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl rfl rfl rfl rfl (by decide +kernel)
    have hz1 := zb_walk (win := some (q, 1)) hf hM.body hbig hw (fun w hw ↦ by cases hw; rfl) hs
      ⟨⟨_, rfl, rfl⟩, trivial⟩ hz
    have hdi : reg st'.data .rdi = q := (hm.regs .rdi (.ptr 4 0) rfl).trans (BitVec.add_zero _)
    have hsi : reg st'.data .rsi = frm 256 m0 + BitVec.ofNat 64 8 := (hm.regs .rsi (.ptr 0 8) rfl).trans (ptr_frm 8)
    have hbuf := (hf.frm_out hM1.body (hM1.rsp.trans (BitVec.add_zero _)) hS (o := 8) (n := 144) (by decide)
      (by decide)).1
    refine Eventually.bind (Spec.apply (hst σ) hpc'.1 ⟨(hM1.callOk hf hS (by decide) (tk := []) (L' := blk m0 q)
      (.refl _)).1, by rw [hdi]; exact cstr_ok hf hM1 hS hz1, by rw [hsi]; exact hbuf.1,
      by rw [hsi]; exact hbuf.2⟩) fun st2 ⟨h1, h2, h3⟩ ↦ ?_
    obtain ⟨σ1, ef⟩ := of_once h3
    rw [hsi] at ef
    obtain ⟨g1, g2⟩ := frm_g0 (L := blk m0 q) (b := 224) (o := 8) (n := 144) hf (by decide) (by decide)
    exact from57 hp herr hfree h hS hn (h1.trans hpc'.2)
      (hM1.call hf ef h2 hS (L' := blk m0 q) (.refl _) g1 g2 (b := 224) rfl rfl rfl)
  · refine walkI h.1 hf hp hM.body (some (q, 1)) hw none (fun _ hx ↦ nomatch hx) 0 0 0 w28a hpc rfl (bodyC_ok hM)
      trivial ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩
      [(0, 0, 8), (1, 0, 176), (2, 0, 8), (4, 0, 1)] lim_ok (by decide +kernel)
      ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
      dsimp only at hm hcd hpc'
    · exact fin (win := some (q, 1)) hfree h hS hM hw hm hB hs lim_ok rfl rfl (by decide +kernel) (by decide +kernel)
        hpc'
        ((hm.regs .rdi (.ptr 4 0) rfl).trans (BitVec.add_zero _))
        (.inr (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))))
    · exact absurd (z15_t (of_not_f (cond_of hcd (by decide +kernel)))) (no_zero hn hM)
  · refine walkI h.1 hf hp hM.body (some (q, 1)) hw none (fun _ hx ↦ nomatch hx) v 0 0 w28e hpc rfl (bodyC_ok hM)
      trivial ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, ⟨_, v, rfl, rfl, hr8⟩, trivial⟩
      [(0, 0, 8), (1, 0, 176), (2, 0, 8), (4, 0, 1)] lim_ok (by decide +kernel)
      ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
      dsimp only at hm hcd hpc'
    · have hos : WordAt st'.data.dmem osF 8 osT.toNat := by
        have h0 := word_kept hm (r := 2) (c := osF) (sz := 8) (o := 0) (n := 8) (v := osT.toNat) rfl (by decide)
          (by decide +kernel) (Spawn.at0 hv.2)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
      exact fin (win := some (q, 1)) hfree h hS hM hw hm hB hs lim_ok rfl rfl (by decide +kernel) (by decide +kernel)
        hpc'
        ((hm.regs .rdi (.ptr 4 0) rfl).trans (BitVec.add_zero _)) (.inr (.inr
        ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), v, .inl ⟨hv.1, hos⟩,
          out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (.var 1) (by decide +kernel)⟩))
    · exact absurd (z15_t (of_not_f (cond_of hcd (by decide +kernel)))) (no_zero hn hM)

/-- `CString::new`'s result in the frame. -/
def GotC (m0 : MachineData) (q : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (frm 256 m0 + BitVec.ofNat 64 200) 8 q.toNat ∧
    ((WordAt d (frm 256 m0 + BitVec.ofNat 64 192) 8 (2 ^ 64 - 1) ∧
        WordAt d (frm 256 m0 + BitVec.ofNat 64 208) 8 (len m0 + 1) ∧ Zb m0 q d) ∨
      WordAt d (frm 256 m0 + BitVec.ofNat 64 192) 8 (len m0 + 1))

/-- **After `CString::new`.** -/
theorem from10 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hst : Stat64Spec rt S0)
    (hts : TryStatxOsSpec rt S0 tb) (hfree : FreeSpec rt S0) (h : AttrPre rt S σ0 tb m0) (hbig : 384 ≤ len m0)
    (hS : 256 + S0 ≤ S) (hn : len m0 + 1 < 2 ^ 63) (hpc : st.pc = Host.addrOf (k + 10))
    (hM : M rt S σ0 m0 8 σ (blk m0 q) [] st.data) (hr : GotC m0 q st.data.dmem) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h (show 256 ≤ S by omega)
  obtain ⟨hq, ⟨ht, hl, hz⟩ | ht⟩ := hr
  · refine walkI h.1 hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) q (BitVec.ofNat 64 (len m0 + 1)) 28 w10
      hpc rfl (body_ok hM) trivial ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact ht⟩, ⟨_, q, rfl, rfl, hq⟩,
        ⟨_, BitVec.ofNat 64 (len m0 + 1), rfl, rfl, by rw [len_val hn]; exact hl⟩, trivial⟩ [(0, 0, 8)]
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have hM1 : M rt S σ0 m0 0 σ (blk m0 q) (krc m0 q) st'.data := hM.leaf hf wins_nil hm hB hs
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 224) rfl rfl rfl (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 248) rfl).trans (ptr_frm 248), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        hm.regs .r14 (.var 1) rfl, hm.regs .r15 (.var 2) rfl, trivial⟩
    have hz1 := zb_walk (win := none) hf hM.body hbig wins_nil (fun _ hw ↦ nomatch hw) hs ⟨⟨_, rfl, rfl⟩, trivial⟩ hz
    have hdi : reg st'.data .rdi = frm 256 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
    have hdx : reg st'.data .rdx = q := hm.regs .rdx (.var 1) rfl
    refine Eventually.bind (TopoOrStop.call (hts σ) hpc'.1
      ⟨hM1.io h.1 (fun _ hp ↦ wsF_named (outs h) hp) hf hS (by decide),
        by rw [hdi]; exact frm_outN h.1 hf hM1 hS (by decide) (by decide),
        by rw [hdx]; exact cstr_ok hf hM1 hS hz1⟩) fun st2 hc ↦ ?_
    rcases hc with ⟨h1, h2, σ1, ef, hr⟩ | hc
    rotate_left
    · exact .done _ (.inr hc)
    rw [hdi] at ef hr
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hr
    obtain ⟨g1, g2⟩ := frm_g (L := blk m0 q) (b := 224) (o := 8) (n := 176) hf (by decide) (by decide)
    exact from28 hp herr hst hfree h hbig hS hn (h1.trans hpc'.2)
      (hM1.call hf ef h2 hS (L' := blk m0 q) (.refl _) g1 g2 (b := 224) rfl rfl rfl)
      (zb_call hf hM1 ef hS (fun p hp ↦ hp.elim (hf.frm_wr (by decide)) fun hp ↦ .inr (io_ws_in hp)) hz1) hr
  · -- A zero byte in the path.
    have hv := len_val hn
    refine walkI h.1 hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) q (BitVec.ofNat 64 (len m0 + 1)) 0 w10e
      hpc rfl (body_ok hM) trivial ⟨⟨_, BitVec.ofNat 64 (len m0 + 1), rfl, rfl, by rw [hv]; exact ht⟩,
        ⟨_, q, rfl, rfl, hq⟩, trivial⟩ [(0, 0, 8), (1, 0, 176)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
      (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;>
      obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
    · have h1 := congrArg BitVec.toNat (of_eq (a := .var 2) (b := .lit 18446744073709551615)
        (cond_of hcd (by decide +kernel)))
      rw [lit_nat (by decide)] at h1
      have h1 : (BitVec.ofNat 64 (len m0 + 1)).toNat = _ := h1
      omega
    · have h1 := congrArg BitVec.toNat (and64.symm.trans (of_eq (a := .bin .and .W64 (.var 2) (.var 2)) (b := .lit 0)
        (cond_of hcd (by decide +kernel))))
      rw [lit_nat (by decide)] at h1
      have h1 : (BitVec.ofNat 64 (len m0 + 1)).toNat = _ := h1
      omega
    · exact fin (win := none) hfree h hS hM wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ rfl rfl
        (by decide +kernel) (by decide +kernel) hpc' (hm.regs .rdi (.var 1) rfl) (.inr (.inr
        ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), _, .inr rfl,
          out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (.label nulMsgLabel) (by decide +kernel)⟩))

/-- **`run_with_cstr_allocating::<FileAttr>` meets its contract**, with 256 bytes of stack besides its calls' `S0`. -/
theorem cstr_stat_spec (hp : NativeRustcX64.Placed code k) (hcn : CStrNewSpec rt S0) (herr : ErrnoLocationSpec rt S0 c)
    (hst : Stat64Spec rt S0) (hts : TryStatxOsSpec rt S0 tb) (hfree : FreeSpec rt S0) (hS : 256 + S0 ≤ S) :
    CStrStatSpec rt S tb := by
  rintro σ0 m0 ⟨h, hbig⟩
  rw [show Kraken.label! cstrStatLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hf := fn_ok h (show 256 ≤ S by omega)
  have hB0 : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine walkI (st := ⟨m0, Host.addrOf (k + 0)⟩) h.1 hf hp hB0 none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 10 wEntry
    rfl rfl ⟨((ptr_frm 256).trans (frm_top 256 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    [(0, 0, 256)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ0 [] [] st'.data := Md.start hf hB0 wins_nil h.1.1.1.2.1 hm hB hs
    ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel)
    ⟨(hm.regs .rbp (.ptr 0 248) rfl).trans (ptr_frm 248), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
      trivial⟩
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = frm 256 m0 + BitVec.ofNat 64 192 :=
    (hm.regs .rdi (.ptr 0 192) rfl).trans (ptr_frm 192)
  have hsi : reg st'.data .rsi = reg m0 .rsi := hm.regs .rsi (.reg .rsi) rfl
  have hdx : reg st'.data .rdx = reg m0 .rdx := hm.regs .rdx (.reg .rdx) rfl
  have cb : ∀ {a : BitVec 64} {n : Nat}, CallerBytes σ0 S m0 a n → CallerBytes σ0 S0 st'.data a n := fun hc ↦
    hB.callerBytes hf.pre hrsp hS hc fun _ _ ↦ not_inBlks_nil
  refine Eventually.bind (TopoOrStop.call (hcn σ0) hpc'.1 ⟨hM1.callOk hf hS (by decide) (L' := []) (.refl _),
    by rw [hdi]; exact (hf.frm_out hB hrsp hS (by decide) (by decide)).1, by rw [hsi, hdx]; exact cb h.2.2,
    by rw [hdx]; exact Nat.le_trans (by decide) hbig,
    cb (io_img_rs h.1 (List.mem_append_right _ (List.mem_map.mpr ⟨(cstrNewPool, 16), List.mem_append_right _ (by
      simp [topoImageCallees, cstrNewPool]), rfl⟩)) (Nat.zero_lt_succ _)).1,
    (io_img h.1).2.2.2.2.1 cstrNewPool (by simp [topoAligned16, cstrNewPool])⟩) fun st2 hc ↦ ?_
  rcases hc with ⟨h1, h2, σ1, q, ef, hn, h8, hr⟩ | hc
  rotate_left
  · exact .done _ (.inr hc)
  rw [hdi, hdx] at ef hr
  rw [hdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at h8
  rw [hdx] at hn
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at hr
  obtain ⟨g1, g2⟩ := frm_g0 (L := []) (b := 224) (o := 192) (n := 32) hf (by decide) (by decide)
  exact from10 hp herr hst hts hfree h hbig hS hn (h1.trans hpc'.2)
    (hM1.call hf ef h2 hS (L' := []) (.refl _) g1 g2 (b := 224) rfl rfl rfl) ⟨h8, hr⟩

#guard_axioms cstr_stat_spec

end

end

end ProverAsm.Runtime.Topo.Stat.CStrStat
