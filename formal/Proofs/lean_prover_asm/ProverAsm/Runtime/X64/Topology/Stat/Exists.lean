module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Io
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.FsExists
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FsExists
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `exists` meets its contract

It calls `metadata`. After an error it reads the error's kind: a constant message has it at `16`, a code's comes from
`decode_error_kind`, which it calls through `OS_FUNCTIONS`. The other two kinds of error do not occur (`StatErr`).

## The walks

The frame is 224 bytes, `metadata`'s result at `16`. The cuts are the calls' returns, `10` and `32`, and the jump
through the table of the error's tag, at `15`, whose targets are `19` (tag `0`) and `27` (tag `2`).
-/

namespace ProverAsm.Runtime.Topo.Stat.Exists

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn frm Wr ptr_frm frm_top wins_nil at0)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FsExists (code jumpTargets)

@[expose] public section

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 216), (.rbx, .ptr 1 0)]

/-- `metadata`'s tag `t`, and its error. -/
def tagK (t : Nat) : List Write := [⟨0, 16, 8, .lit t⟩]
@[inherit_doc tagK]
def tagE : List Write := [⟨0, 16, 8, .lit 2⟩, ⟨0, 24, 8, .var 1⟩]

/-- `OS_FUNCTIONS` holds std's table. -/
def osK : List Write := [⟨2, 0, 8, .label hrkOsTable⟩]

/-- The jump's target from the table's word at `o`. -/
def tgt (o : Nat) : Sym := .bin .add .W64 (.label ".LJTI1108_0") (.un (.sext .W32) .W64 (.load 10 o 4))

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (stS 224 [16] [] [(.rsp, .ptr 0 224), (.rdi, .ptr 1 0)])
sym_walk w10a := run code jumpTargets [] 10 (stS 224 [16] [] body [] (tagK 0))
sym_walk w10b := run code jumpTargets [] 10 (stS 224 [16] [] body [] (tagK 1))
sym_walk w10e := run code jumpTargets [15] 10 (stS 224 [16] [] body [] tagE)
sym_walk w15m := run code jumpTargets [] 15 (stS 224 [16] [] (body ++ [(.r15, .lit 0)]))
sym_walk w15c := run code jumpTargets [] 15 (stS 224 [16] [] (body ++ [(.r15, .lit 2)]))
sym_walk w19 := run code jumpTargets [] 19 (stS 224 [16] [] (body ++ [(.r14, .label nulMsgLabel), (.r15, .lit 0)]))
sym_walk w27 := run code jumpTargets [] 27 (stS 224 [16] [] body [] osK)
sym_walk w32 := run code jumpTargets [] 32 (stS 224 [16] [] (body ++ [(.r15, .lit 2)]))

@[expose] public section

/-- The result. -/
abbrev ou (m0 : MachineData) : Option Blk := some (reg m0 .rdi, 16)

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 192), (.r14, 200), (.r15, 208), (.rbp, 216)]
@[inherit_doc pu]
def cs : List Reg64 := [.r12, .r13]

/-- What the registers hold through the body, and with the error `v` of tag `t`. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbp, frm 224 m0 + BitVec.ofNat 64 216), (.rbx, reg m0 .rdi)]
@[inherit_doc kr0]
def krv (v : BitVec 64) (t : Nat) : List (Reg64 × BitVec 64) := [(.r14, v), (.r15, BitVec.ofNat 64 t)]

/-- **A state of the body.** -/
abbrev M [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (kr : List (Reg64 × BitVec 64)) (m : MachineData) : Prop :=
  Md rt S 224 σ0 [] (wsF (ou m0)) σ0.live m0 pu cs d σ [] (kr0 m0 ++ kr) m

/-- The contract's precondition. -/
structure Entry [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData) :
    Prop where
  io : IoOk rt S σ0 tb [] m0
  out : OutN σ0 S tb m0 (reg m0 .rdi) 16
  src : CallerBytes σ0 S m0 (reg m0 .rsi) (reg m0 .rdx).toNat

/-- The result's words. -/
def Res [Host] (d : DataMem) (o : BitVec 64) : Prop :=
  (WordAt d o 1 0 ∧ ∃ b ≤ 1, WordAt d (o + 1#64) 1 b) ∨
    (WordAt d o 1 1 ∧ ∃ v, StatErr d v ∧ WordAt d (o + 8#64) 8 v.toNat)

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    Eff rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 16 p ∨ IoG p) [] [] m0 st.data ∧
      Res st.data.dmem (reg m0 .rdi)) ∨ TopoOut st

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret a b v : BitVec 64}

theorem outs (he : Entry rt S σ0 tb m0) : ∀ o ∈ ou m0, OutN σ0 S tb m0 o.1 o.2 := fun o ho ↦ by
  cases ho
  exact he.out

theorem Entry.fn (he : Entry rt S σ0 tb m0) (hS : 224 ≤ S) : Fn rt S 224 σ0 [] (wsF (ou m0)) rsI m0 :=
  io_fn he.io (fun o ho ↦ ⟨outs he o ho, by cases ho; exact Nat.zero_lt_succ _⟩) hS

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ kr m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (EI 224 (ou m0) none none m0 a b ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 216).symm, hM.kr.2.1.trans (BitVec.add_zero _).symm, trivial⟩

omit [Host] in
/-- A word of two bytes, by its bytes. -/
theorem two {d : DataMem} {o : BitVec 64} {x y w : Nat} (h : WordAt d o 2 w) (hx : x < 256) (hy : y < 256)
    (e0 : some (UInt8.ofNat (w / 256 ^ 0)) = some (byteOf (BitVec.ofNat 64 x) 0))
    (e1 : some (UInt8.ofNat (w / 256 ^ 1)) = some (byteOf (BitVec.ofNat 64 y) 0)) :
    WordAt d o 1 x ∧ WordAt d (o + 1#64) 1 y := by
  have h0 := h.byte (i := 0) (by decide)
  have h1 := h.byte (i := 1) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  have ex : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ey : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have g0 := word1 (x := BitVec.ofNat 64 x) (by omega) (h0.trans e0)
  have g1 := word1 (x := BitVec.ofNat 64 y) (by omega) (h1.trans e1)
  rw [ex] at g0
  rw [ey] at g1
  exact ⟨g0, g1⟩

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret a b v : BitVec 64} {st : MachineState}

/-- What a walk with a result writes. -/
theorem lim_ok : LimIn ((frm 224 m0, 224) :: (wsF (ou m0) ++ [])) [(1, 0, 16)] := ⟨⟨_, rfl, rfl⟩, trivial⟩

/-- **A return leaf.** -/
theorem ret_leaf (hf : Fn rt S 224 σ0 [] (wsF (ou m0)) rsI m0) (hM : M rt S σ0 m0 8 σ kr m) {Sy : SState}
    (hm : Match (EI 224 (ou m0) none none m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ [] st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 224 8).eval (EI 224 (ou m0) none none m0 a b ret m)))
    (hd : Sy.reg .rsp = some (.ptr 0 232)) (hpo : HashSet.poppedOk pu Sy = true) (hc : HashSet.keepsAll cs Sy = true)
    (hr : Res st.data.dmem (reg m0 .rdi)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨h1, h2, h3⟩ := hM.retn hf hm hB (.refl _) (.refl _) (fun p hp ↦ ws_out hp) hpc hd hpo hc
    (by decide +kernel)
  exact .done _ (.inl ⟨h1, h2, σ, h3, hr⟩)

/-- The two bytes of an answer. -/
theorem ans {Sy : SState} (hm : Match (EI 224 (ou m0) none none m0 a b ret m) Sy st.data) {w x y : Nat} (hw : w < 65536)
    (hf : ∀ i < 2, findWrite 1 (0 + i) Sy.mem = some (.lit w, i)) (hx : x < 256) (hy : y ≤ 1)
    (e0 : some (UInt8.ofNat (w / 256 ^ 0)) = some (byteOf (BitVec.ofNat 64 x) 0))
    (e1 : some (UInt8.ofNat (w / 256 ^ 1)) = some (byteOf (BitVec.ofNat 64 y) 0)) (h0 : x = 0) :
    Res st.data.dmem (reg m0 .rdi) := by
  have h := word_written hm (r := 1) (o := 0) (n := 2) (b := reg m0 .rdi) (sz := 16) rfl (by decide) (v := .lit w) hf
    (by rw [lit_nat (by omega)]; exact hw)
  rw [lit_nat (by omega), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  obtain ⟨g0, g1⟩ := two h hx (by omega) e0 e1
  subst h0
  exact .inl ⟨g0, y, hy, g1⟩

/-- The first byte of an error. -/
theorem one {Sy : SState} (hm : Match (EI 224 (ou m0) none none m0 a b ret m) Sy st.data)
    (hf : ∀ i < 1, findWrite 1 (0 + i) Sy.mem = some (.lit 1, i)) : WordAt st.data.dmem (reg m0 .rdi) 1 1 := by
  have h := word_written hm (r := 1) (o := 0) (n := 1) (b := reg m0 .rdi) (sz := 16) rfl (by decide) (v := .lit 1) hf
    (by rw [lit_nat (by decide)]; decide)
  rwa [lit_nat (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

/-- **After `decode_error_kind`.** -/
theorem from32 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 tb m0) (hS : 224 ≤ S) (hpc : st.pc = Host.addrOf (k + 32))
    (hM : M rt S σ0 m0 8 σ (krv v 2) st.data) (hv : OsErr st.data.dmem v) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn hS
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 0 w32 hpc rfl
    (allOf_append (body_ok hM) ⟨hM.kr.2.2.2.1, trivial⟩) trivial trivial [(1, 0, 16)] lim_ok (by decide +kernel)
    ⟨fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, -, hpc'⟩ := hh <;>
    dsimp only at hm hpc'
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (ans hm (w := 0) (x := 0) (y := 0) (by decide) (by decide +kernel) (by decide) (by decide) rfl rfl rfl)
  · have hos : WordAt st'.data.dmem osF 8 osT.toNat := by
      have h0 := word_kept hm (r := 2) (c := osF) (sz := 8) (o := 0) (n := 8) (v := osT.toNat) rfl (by decide)
        (by decide +kernel) (at0 hv.2)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have h8 := out_val hm (r := 1) (sz := 16) (o := 8) rfl (by decide) (.reg .r14) (by decide +kernel)
      hM.kr.2.2.1
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inr ⟨one hm (by decide +kernel), v, .inl ⟨hv.1, hos⟩, h8⟩)

/-- **A code**: the call of `decode_error_kind`. -/
theorem from27 (hp : NativeRustcX64.Placed code k) (hdk : DecodeKindSpec S0) (he : Entry rt S σ0 tb m0) (hS : 224 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 27)) (hM : M rt S σ0 m0 8 σ (krv v 2) st.data) (hv : OsErr st.data.dmem v) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 224 ≤ S := by omega
  have hf := he.fn hS'
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 32 w27 hpc rfl (body_ok hM) trivial
    ⟨⟨osF, osT, rfl, rfl, at0 hv.2⟩, trivial⟩ [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ (krv v 2) st'.data := hM.leaf hf wins_nil hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 192) rfl
    rfl rfl (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 216) rfl).trans (ptr_frm 216),
      (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _), (hm.regs .r14 (.reg .r14) rfl).trans hM.kr.2.2.1,
      (hm.regs .r15 (.reg .r15) rfl).trans hM.kr.2.2.2.1, trivial⟩
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hok := hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)
  have htab := (hf.rs ((Kraken.label! decodeKindTable).toBitVec, 122) (by simp [rsI])).1
  have hos : WordAt st'.data.dmem osF 8 osT.toNat := by
    have h0 := word_kept hm (r := 2) (c := osF) (sz := 8) (o := 0) (n := 8) (v := osT.toNat) rfl (by decide)
      (by decide +kernel) (at0 hv.2)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  refine Eventually.bind (Spec.apply hdk hpc'.1
    ⟨hok.1.1.1, hok.1.2.1, fun i hi ↦ hB.kept _ (not_zone htab (fun _ _ ↦ not_inBlks_nil) i hi) (htab.1 i hi), htab.2.1⟩) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
  have ef := Eff.of_noEffect hok.1.1 h3 h4
  have hnw := (io_ws he.io).1.1.2.1
  exact from32 hp he hS' (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := []) (.refl _) (fun _ h ↦ h.elim)
    (fun _ _ _ h ↦ h) (b := 192) rfl rfl rfl) ⟨hv.1, hf.call_ws hB ef hrsp hS (L' := []) (.refl _)
      (fun i hi ↦ io_ws_in (.inl (inRange_at hnw hi))) (fun _ _ h ↦ h) hos⟩

/-- **The constant message**: its kind at `16`. -/
theorem from19 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 tb m0) (hS : 224 ≤ S) (hpc : st.pc = Host.addrOf (k + 19))
    (hM : M rt S σ0 m0 8 σ (krv (Kraken.label! nulMsgLabel).toBitVec 0) st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn hS
  refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 0 w19 hpc rfl
    (allOf_append (body_ok hM) ⟨hM.kr.2.2.1, hM.kr.2.2.2.1, trivial⟩) trivial trivial [(1, 0, 16)] lim_ok
    (by decide +kernel) ⟨fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, -, hpc'⟩ := hh <;>
    dsimp only at hm hpc'
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel) (.inr ⟨one hm (by decide +kernel), _,
      .inr rfl, out_word hm (r := 1) (sz := 16) (o := 8) rfl (by decide) (.label nulMsgLabel) (by decide +kernel)⟩)
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (ans hm (w := 0) (x := 0) (y := 0) (by decide) (by decide +kernel) (by decide) (by decide) rfl rfl rfl)

/-- **The jump's target** for the tag `i`, from the table's word at `4 i`. -/
theorem target (he : Entry rt S σ0 tb m0) (hS : 224 ≤ S) (hM : M rt S σ0 m0 8 σ kr m) {i j : Nat} (hi : i < 4)
    {l : Label} (hl : [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"].getD i "" = l)
    (hj : Kraken.label! l = Host.addrOf (k + j))
    (hpc : st.pc = Int64.ofBitVec ((tgt (4 * i)).eval (EI 224 (ou m0) none none m0 a b ret m))) :
    st.pc = Host.addrOf (k + j) := by
  obtain ⟨w, h1, h2⟩ := img_jmp he.io i hi
  have h3 := (he.fn hS).rs_word hM.body (r := ((Kraken.label! ".LJTI1108_0").toBitVec, 16)) (by simp [rsI])
    (o := 4 * i) (n := 4) (by simp only; omega) h1
  rw [hpc, tgt, tab_eval (b := (Kraken.label! ".LJTI1108_0").toBitVec) rfl h3, h2]
  show Int64.ofBitVec (Kraken.label! ([".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"].getD i
    "")).toBitVec = _
  rw [hl, hj]
  exact Int64.ofBitVec_toBitVec _

/-- `metadata`'s result in the frame. -/
def Got [Host] (m0 : MachineData) (d : DataMem) : Prop :=
  WordAt d (frm 224 m0 + BitVec.ofNat 64 16) 8 0 ∨ WordAt d (frm 224 m0 + BitVec.ofNat 64 16) 8 1 ∨
    (WordAt d (frm 224 m0 + BitVec.ofNat 64 16) 8 2 ∧
      ∃ v, StatErr d v ∧ WordAt d (frm 224 m0 + BitVec.ofNat 64 24) 8 v.toNat)

/-- **After `metadata`.** -/
theorem from10 (hp : NativeRustcX64.Placed code k) (hdk : DecodeKindSpec S0) (he : Entry rt S σ0 tb m0) (hS : 224 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 10)) (hM : M rt S σ0 m0 8 σ [] st.data) (hr : Got m0 st.data.dmem) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 224 ≤ S := by omega
  have hf := he.fn hS'
  rcases hr with hr | hr | ⟨hr, v, hv, hr8⟩
  · refine walkI he.io hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 0 w10a hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(1, 0, 16)] lim_ok (by decide +kernel)
      ⟨fun st' hh hB _ _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (ans hm (w := 256) (x := 0) (y := 1) (by decide) (by decide +kernel) (by decide) (by decide) rfl rfl rfl)
  · refine walkI he.io hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w10b hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(1, 0, 16)] lim_ok (by decide +kernel)
      ⟨fun st' hh hB _ _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (ans hm (w := 256) (x := 0) (y := 1) (by decide) (by decide +kernel) (by decide) (by decide) rfl rfl rfl)
  · -- An error: its tag.
    refine walkI he.io hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) v 0 0 w10e hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, ⟨_, v, rfl, rfl, hr8⟩, trivial⟩ [(0, 0, 8)]
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have h15 : (reg st'.data .r15).toNat = v.toNat % 4 :=
      (congrArg BitVec.toNat (hm.regs .r15 (.bin .and .W32 (.un .trunc .W32 (.var 1)) (.lit 3)) rfl)).trans and3
    have mk : ∀ t < 4, v.toNat % 4 = t → M rt S σ0 m0 8 σ (krv v t) st'.data := fun t ht h ↦ hM.leaf hf wins_nil hm hB
      hs
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 192) rfl rfl rfl (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 216) rfl).trans (ptr_frm 216), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        hm.regs .r14 (.var 1) rfl, BitVec.eq_of_toNat_eq (by
          rw [h15, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), trivial⟩
    rcases hv with hv | rfl
    · have hM1 := mk 2 (by decide) hv.1
      have hos : WordAt st'.data.dmem osF 8 osT.toNat := by
        have h0 := word_kept hm (r := 2) (c := osF) (sz := 8) (o := 0) (n := 8) (v := osT.toNat) rfl (by decide)
          (by decide +kernel) (at0 hv.2)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
      refine walkI he.io hf hp hM1.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w15c hpc' rfl
        (allOf_append (body_ok hM1) ⟨hM1.kr.2.2.2.1, trivial⟩) trivial trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
        (by decide +kernel) ⟨fun st2 hh2 hB2 hs2 _ ↦ ?_, trivial⟩
      obtain ⟨hm2, -, hpc2⟩ := hh2
      dsimp only at hm2 hpc2
      have hM2 : M rt S σ0 m0 8 σ (krv v 2) st2.data := hM1.leaf hf wins_nil hm2 hB2 hs2 ⟨⟨_, rfl, rfl⟩, trivial⟩
        (b := 192) rfl rfl rfl (by decide +kernel) ⟨(hm2.regs .rbp (.ptr 0 216) rfl).trans (ptr_frm 216),
          (hm2.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
          (hm2.regs .r14 (.reg .r14) rfl).trans hM1.kr.2.2.1, hm2.regs .r15 (.lit 2) rfl, trivial⟩
      have hos2 : WordAt st2.data.dmem osF 8 osT.toNat := by
        have h0 := word_kept hm2 (r := 2) (c := osF) (sz := 8) (o := 0) (n := 8) (v := osT.toNat) rfl (by decide)
          (by decide +kernel) (at0 hos)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
      exact from27 hp hdk he hS (target he hS' hM1 (i := 2) (j := 27) (by decide) rfl (hp.label (j := 27) rfl) hpc2) hM2
        ⟨hv.1, hos2⟩
    · have hM1 := mk 0 (by decide)
        ((io_img he.io).2.2.2.2.2.2.1 nulMsgLabel (by simp [topoMessages, nulMsgLabel]))
      refine walkI he.io hf hp hM1.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w15m hpc' rfl
        (allOf_append (body_ok hM1) ⟨hM1.kr.2.2.2.1, trivial⟩) trivial trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩
        (by decide +kernel) ⟨fun st2 hh2 hB2 hs2 _ ↦ ?_, trivial⟩
      obtain ⟨hm2, -, hpc2⟩ := hh2
      dsimp only at hm2 hpc2
      exact from19 hp he hS' (target he hS' hM1 (i := 0) (j := 19) (by decide) rfl (hp.label (j := 19) rfl) hpc2)
        (hM1.leaf hf wins_nil hm2 hB2 hs2 ⟨⟨_, rfl, rfl⟩, trivial⟩ (b := 192) rfl rfl rfl (by decide +kernel)
          ⟨(hm2.regs .rbp (.ptr 0 216) rfl).trans (ptr_frm 216),
            (hm2.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
            (hm2.regs .r14 (.reg .r14) rfl).trans hM1.kr.2.2.1, hm2.regs .r15 (.lit 0) rfl, trivial⟩)

/-- **`exists` meets its contract**, with 224 bytes of stack besides its calls' `S0`. -/
theorem fs_exists_spec (hp : NativeRustcX64.Placed code k) (hmd : MetadataSpec rt S0 tb) (hdk : DecodeKindSpec S0)
    (hS : 224 + S0 ≤ S) : FsExistsSpec rt S tb := by
  rintro σ0 m0 ⟨h1, h2, h3⟩
  rw [show Kraken.label! fsExistsLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Entry rt S σ0 tb m0 := ⟨h1, h2, h3⟩
  have hf := he.fn (show 224 ≤ S by omega)
  have hB0 : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine walkI (st := ⟨m0, Host.addrOf (k + 0)⟩) he.io hf hp hB0 none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 10
    wEntry
    rfl rfl ⟨((ptr_frm 224).trans (frm_top 224 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    [(0, 0, 224)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ0 [] st'.data := Md.start hf hB0 wins_nil h1.1.1.2.1 hm hB hs
    ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel)
    ⟨(hm.regs .rbp (.ptr 0 216) rfl).trans (ptr_frm 216), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
      trivial⟩
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hdi : reg st'.data .rdi = frm 224 m0 + BitVec.ofNat 64 16 := (hm.regs .rdi (.ptr 0 16) rfl).trans (ptr_frm 16)
  have hsi : reg st'.data .rsi = reg m0 .rsi := hm.regs .rsi (.reg .rsi) rfl
  have hdx : reg st'.data .rdx = reg m0 .rdx := hm.regs .rdx (.reg .rdx) rfl
  refine Eventually.bind (TopoOrOut.call (hmd σ0) hpc'.1 ⟨hM1.io h1 (fun _ hp ↦ wsF_named (outs he) hp) hf hS (by decide),
    by rw [hdi]; exact frm_outN h1 hf hM1 hS (by decide) (by decide), by
      rw [hsi, hdx]
      exact hB.callerBytes hf.pre hrsp hS h3 fun _ _ ↦ not_inBlks_nil⟩) fun st2 hc ↦ ?_
  rcases hc with ⟨k1, k2, σ1, ef, hr⟩ | hc
  rotate_left
  · exact .done _ (.inr hc)
  rw [hdi] at ef hr
  unfold AttrRes at hr
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hr
  obtain ⟨g1, g2⟩ := frm_g (L := []) (b := 192) (o := 16) (n := 176) hf (by decide) (by decide)
  exact from10 hp hdk he hS (k1.trans hpc'.2) (hM1.call hf ef k2 hS (L' := []) (.refl _) g1 g2 (b := 192) rfl rfl rfl)
    hr

#guard_axioms fs_exists_spec

end

end

end ProverAsm.Runtime.Topo.Stat.Exists
