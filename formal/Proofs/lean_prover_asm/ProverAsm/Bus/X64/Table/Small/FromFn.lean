module

public import ProverAsm.Bus.X64.Table.Small.FnWalks
import ProverAsm.Runtime.LibcWitness.Confine
import ProverAsm.Heavy

/-!
# `message_small`'s rows: `array::try_from_fn`

`from_fn`: for a closure that returns the scalar `f i` for each `i < half`, with `half ≤ 4`, the eight scalars at the destination are `f`'s below `half` and zero from there on.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT limb limbN den_cons eq_of_addT)
open ProverAsm.Bus.X64.Table.Fold

@[expose] public section

/-- The first `n` of the scalars `f`, then zeros. -/
def padF (n : Nat) (f : Nat → F192) (l : Nat) : F192 := if l < n then f l else ⟨0, 0, 0⟩

/-- The eight scalars `f` at `a`, 24 bytes each. -/
def EsW (d : DataMem) (a : BitVec 64) (f : Nat → F192) : Prop := ∀ l < 8, ∀ c < 3, WAt d a (24 * l + 8 * c) (limb (f l) c)

/-- **A closure's entry**, called by the `try_from_fn` entered at `y.m0` for the index `i`: `C` the closure's environment, the slot for its result in the caller's frame. -/
structure CloPre (y : Cx) (C : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  rdi : reg d .rdi = rspOf y.m0 - 288#64 + 8#64
  rsi : reg d .rsi = C
  rdx : reg d .rdx = BitVec.ofNat 64 i
  rsp : rspOf d = rspOf y.m0 - 288#64
  df : d.df = false
  kept : Kept y.m0.dmem d.dmem
  same : SameOutside y.m0.dmem d.dmem (scratch y.m0 y.S)

/-- **A closure's return** with the scalar `v`. -/
structure CloPost (y : Cx) (v : F192) (st st' : MachineState) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  regs : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r
  df : st'.data.df = st.data.df
  kept : Kept st.data.dmem st'.data.dmem
  same : SameOutside st.data.dmem st'.data.dmem (InRange (rspOf y.m0 - 288#64 + 8#64) 24)
  val : ∀ c < 3, WAt st'.data.dmem (rspOf y.m0 - 288#64) (8 + 8 * c) (limb v c)

/-- **The closure at `l`** returns `f i` for each index below `half`. -/
def Clo [Host] (y : Cx) (l : Label) (C : BitVec 64) (half : Nat) (f : Nat → F192) : Prop :=
  ∀ i < half, ∀ st : MachineState, st.pc = Kraken.label! l → CloPre y C i st.data → Eventually (step1 Host.exe) (CloPost y (f i) st) st

/-- **The entry of `try_from_fn`**: the destination `D`, and at `E` its environment: the number `half` at `H`, the closure's environment `C`, and the vtable that ends with the slot at `V`. -/
structure FnPre [Kraken.Labels] (y : Cx) (D E H C V : BitVec 64) (l : Label) (half : Nat) : Prop where
  good : Good y
  fsz : y.fsz = 288
  rdi : reg y.m0 .rdi = D
  rsi : reg y.m0 .rsi = E
  dst : WObj y D 192
  env : Obj y E 24
  cnt : Obj y H 8
  slot : Obj y V 8
  wH : WAt y.m0.dmem E 0 H
  wC : WAt y.m0.dmem E 8 C
  wV : WAt y.m0.dmem E 16 (V - 40#64)
  val : word y.m0.dmem H = BitVec.ofNat 64 half
  clo : word y.m0.dmem V = (Kraken.label! l).toBitVec
  le : half ≤ 4

/-- **The return of `try_from_fn`**. -/
structure FnPost (y : Cx) (D : BitVec 64) (f : Nat → F192) (st' : MachineState) : Prop where
  pc : st'.pc = retOf y.m0
  rsp : rspOf st'.data = rspOf y.m0 + 8#64
  regs : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = y.m0.regs.get64 r
  df : st'.data.df = false
  kept : Kept y.m0.dmem st'.data.dmem
  same : SameOutside y.m0.dmem st'.data.dmem fun a ↦ scratch y.m0 y.S a ∨ InRange D 192 a
  val : EsW st'.data.dmem D f

/-! ## The checks of the walks -/

/-- The first `n` rows in the frame, named. -/
def rowT (n : Nat) : Tab := (List.range n).flatMap fun l ↦ (List.range 3).map fun c ↦ (.mem 0 (40 + 24 * l + 8 * c), nmT (3 * l + c))

/-- The rows before `j`, and the row `j` in the slot. -/
def slotT (j : Nat) : Tab := rowT j ++ (List.range 3).map fun c ↦ (.mem 0 (8 + 8 * c), nmT (3 * j + c))

/-- The destination with `n` rows. -/
def outT (n : Nat) : Tab := (List.range 8).flatMap fun l ↦ (List.range 3).map fun c ↦ (.mem 1 (24 * l + 8 * c), if l < n then nmT (3 * l + c) else [])

/-- `half ≤ n` as the code tests it. -/
def cndT (n : Nat) : SBool := if n = 0 then .cmp .eq .W64 (.load 2 0 8) (.lit 0) else .or (.cmp .ult .W64 (.load 2 0 8) (.lit n)) (.cmp .eq .W64 (.load 2 0 8) (.lit n))

def fnCh : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .r12, .r14, .r15]

def savedV (e : Bool) : List (Reg64 × Sym) :=
  if e then [(.rbx, .reg .rbx), (.r12, .reg .r12), (.r14, .reg .r14), (.r15, .reg .r15)]
  else [(.rbx, .load 0 256 8), (.r12, .load 0 264 8), (.r14, .load 0 272 8), (.r15, .load 0 280 8)]

/-- The leaf that returns, with `n` rows. -/
def retC (p : Ph) (e : Bool) (n : Nat) (t0 : Tab) (S : SState) : Bool :=
  (tabAt t0 S ((outT n).map (·.1))).any (sameT · (outT n)) && writesWithin S p.lim && sameRegs (p.S []) S fnCh && decide (S.reg .rsp = some (.ptr 0 296)) && (savedV e).all fun q ↦ decide (S.reg q.1 = some q.2)

/-- The leaf that calls the closure, with `n` rows; it writes the frame below `hi` only. -/
def callC (hi n : Nat) (t0 : Tab) (S : SState) (rs : List (Reg64 × Sym)) : Bool :=
  (tabAt t0 S ((rowT n).map (·.1))).any (sameT · (rowT n)) && writesWithin S [(0, 0, hi)] &&
    (([(.rsp, .ptr 0 0), (.rdi, .ptr 0 8), (.rdx, .lit n), (.rbp, .reg .rbp), (.r13, .reg .r13)] : List (Reg64 × Sym)) ++ rs).all fun q ↦ decide (S.reg q.1 = some q.2)

/-- The walk from the return of call `j`. -/
def fnChk (j : Nat) : Bool := match run fnCode (jumpTable fnCode) [] (17 + 10 * j) (fnP.S []) with
  | some [⟨[(c, true)], S, .ret a⟩, ⟨[(c', false)], S', .callAt t r⟩] => decide (c = cndT (j + 1)) && decide (c' = cndT (j + 1)) && decide (a = .load 0 288 8) && decide (t = .reg .r15) &&
      decide (r = 17 + 10 * (j + 1)) && retC fnP false (j + 1) (slotT j) S && callC 256 (j + 1) (slotT j) S' [(.rsi, .reg .r14), (.rbx, .ptr 1 0), (.r12, .ptr 2 0), (.r14, .reg .r14), (.r15, .reg .r15)]
  | _ => false

/-- The walk from the entry. -/
def fnChk0 : Bool := match run fnCode (jumpTable fnCode) [] 0 (fnE.S []) with
  | some [⟨[(c, true)], S, .ret a⟩, ⟨[(c', false)], S', .callAt t r⟩] => decide (c = cndT 0) && decide (c' = cndT 0) && decide (a = .load 0 288 8) && decide (t = .load 4 0 8) &&
      decide (r = 17) && retC fnE true 0 [] S && callC 288 0 [] S' [(.rsi, .load 3 8 8), (.rbx, .ptr 1 0), (.r12, .ptr 2 0), (.r14, .load 3 8 8), (.r15, .load 4 0 8)] &&
      ([(256, .rbx), (264, .r12), (272, .r14), (280, .r15)] : List (Nat × Reg64)).all fun q ↦ decide (symAt S' (.mem 0 q.1) = some (.reg q.2))
  | _ => false

end

theorem fnChk_ok : ∀ j < 4, fnChk j = true := by decide +kernel
theorem fnChk0_ok : fnChk0 = true := by decide +kernel
theorem fnS_ok : stFree none (fnP.S []) = true ∧ stFree none (fnE.S []) = true := by decide +kernel

public section

/-- The step relation of the whole code takes each step. -/
theorem lift1 [Host] : ∀ s P, step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe s P → Eventually (step1 Host.exe) P s := fun _ _ h ↦ LibcWitness.stepAny (step1Acc_iff.mp h)

theorem in_true {p : Ph} {bs : List (BitVec 64 × Nat)} : p.In (fun _ ↦ True) (fun _ ↦ True) bs := fun _ _ _ _ _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩

/-- A table of the same values. -/
theorem sameT_den {t t' : Tab} (h : sameT t t' = true) {b : Nat → BitVec 64} {v : Loc → BitVec 64} (ht : ∀ e ∈ t, v e.1 = den b e.2) : ∀ e ∈ t', v e.1 = den b e.2 := fun e he ↦ by
  have h1 := List.all_eq_true.mp h e he
  split at h1
  · rename_i l hl
    rw [ht _ (mem_lookup hl)]
    exact eq_of_addT (of_decide_eq_true h1)
  · cases h1

theorem mem_rowT {n l c : Nat} (hl : l < n) (hc : c < 3) : (Loc.mem 0 (40 + 24 * l + 8 * c), nmT (3 * l + c)) ∈ rowT n :=
  List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩

theorem mem_outT {n l c : Nat} (hl : l < 8) (hc : c < 3) : (Loc.mem 1 (24 * l + 8 * c), if l < n then nmT (3 * l + c) else []) ∈ outT n :=
  List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩

variable [Host] {y : Cx} {D E H C V : BitVec 64} {l : Label} {half kf : Nat} {f : Nat → F192} {st : MachineState} {R : MachineState → Prop}

/-- A word of the frame of `try_from_fn`. -/
abbrev frW (y : Cx) (d : MachineData) (o : Nat) : BitVec 64 := word d.dmem (rspOf y.m0 - 288#64 + BitVec.ofNat 64 o)

/-- **After call `j`**: the rows before `j` are in the frame, row `j` in the slot. -/
structure FnSt (y : Cx) (kf j : Nat) (D H C : BitVec 64) (l : Label) (f : Nat → F192) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kf + (17 + 10 * j))
  rsp : rspOf st.data = rspOf y.m0 - 288#64 + 8#64
  rbx : reg st.data .rbx = D
  r12 : reg st.data .r12 = H
  r14 : reg st.data .r14 = C
  r15 : reg st.data .r15 = (Kraken.label! l).toBitVec
  rbp : reg st.data .rbp = reg y.m0 .rbp
  r13 : reg st.data .r13 = reg y.m0 .r13
  df : st.data.df = false
  kept : Kept y.m0.dmem st.data.dmem
  same : SameOutside y.m0.dmem st.data.dmem (scratch y.m0 y.S)
  sbx : frW y st.data 256 = reg y.m0 .rbx
  s12 : frW y st.data 264 = reg y.m0 .r12
  s14 : frW y st.data 272 = reg y.m0 .r14
  s15 : frW y st.data 280 = reg y.m0 .r15
  rows : ∀ i < j, ∀ c < 3, frW y st.data (40 + 24 * i + 8 * c) = limb (f i) c
  row : ∀ c < 3, frW y st.data (8 + 8 * c) = limb (f j) c

omit [Host] in
theorem word_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a = word d a := by
  unfold word
  rw [loadInt_congr fun i hi ↦ h i hi]

theorem FnPre.base (h : FnPre y D E H C V l half) : (rspOf y.m0 - 288#64).toNat = (rspOf y.m0).toNat - 288 ∧ 288 ≤ (rspOf y.m0).toNat ∧ 288 ≤ y.S ∧ y.S ≤ (rspOf y.m0).toNat ∧
    (rspOf y.m0).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := h.good.rsp; have h2 := h.good.room
  rw [h.fsz] at h2
  exact ⟨ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 288) (by omega), by omega, h2, h1.1, h1.2⟩

theorem FnPre.frame (h : FnPre y D E H C V l half) {o : Nat} (ho : o < 296) : (rspOf y.m0 - 288#64 + BitVec.ofNat 64 o).toNat = (rspOf y.m0).toNat - 288 + o := by
  have := h.base
  rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), this.1]

theorem FnPre.scr (h : FnPre y D E H C V l half) {a : BitVec 64} (h1 : (rspOf y.m0).toNat - 288 ≤ a.toNat) (h2 : a.toNat < (rspOf y.m0).toNat) : scratch y.m0 y.S a := by
  have := h.base
  exact (h.good.scr a).2 (by omega)

/-- The regions of a walk after a call. -/
abbrev bsF (y : Cx) (D H : BitVec 64) : List (BitVec 64 × Nat) := [(rspOf y.m0 - 288#64, 296), (D, 192), (H, 8)]

theorem FnPre.rgP (h : FnPre y D E H C V l half) : Rgs y fnP (bsF y D H) := by
  refine ⟨by rw [h.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
  · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
    interval_cases i <;> first | (cases hb; exact h.cnt) | exact absurd hro (by decide)
  · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
    interval_cases i <;> first | (cases hb; exact h.dst) | exact absurd (by decide) hro
  · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
    have hi' : i' < 3 := (List.getElem?_eq_some_iff.1 hb').1
    interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | exact absurd (by decide) hro | exact absurd (by decide) hro'

theorem FnPre.rgE (h : FnPre y D E H C V l half) : Rgs y fnE (bsF y D H ++ [(E, 24), (V, 8)]) := by
  refine ⟨by rw [h.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
  · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
    interval_cases i <;> first | (cases hb; first | exact h.cnt | exact h.env | exact h.slot) | exact absurd hro (by decide)
  · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
    interval_cases i <;> first | (cases hb; exact h.dst) | exact absurd (by decide) hro
  · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
    have hi' : i' < 5 := (List.getElem?_eq_some_iff.1 hb').1
    interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | exact absurd (by decide) hro | exact absurd (by decide) hro'

/-- The aligned stores' places. -/
theorem FnPre.al (h : FnPre y D E H C V l half) {env : Env} (hb : env.base 0 = rspOf y.m0 - 288#64) : ∀ q ∈ fnAl, (q.1.eval env).toNat < q.2 := by
  intro q hq
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
  have h1 := h.base; have h2 := h.good.al
  have ho' : o < 296 ∧ o % 16 = 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
  show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  have e : BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o := BitVec.ofInt_natCast ..
  rw [hb, e]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h.frame ho'.1]
  omega

/-- The code's test. -/
theorem FnPre.cnd (h : FnPre y D E H C V l half) {n : Nat} (hn : n ≤ 4) {env : Env} (hl : env.load 2 0 8 = BitVec.ofNat 64 half) : (cndT n).eval env = decide (half ≤ n) := by
  have hh := h.le
  have h1 : ∀ n ≤ 4, (SBool.cmp .eq .W64 (.load 2 0 8) (.lit n)).eval env = decide (half = n) := fun n hn ↦ by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hl]
    interval_cases half <;> interval_cases n <;> rfl
  have h2 : ∀ n ≤ 4, (SBool.cmp .ult .W64 (.load 2 0 8) (.lit n)).eval env = decide (half < n) := fun n hn ↦ by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hl]
    interval_cases half <;> interval_cases n <;> rfl
  unfold cndT
  split
  · subst n
    rw [h1 0 (by decide)]
    simp
  · simp only [SBool.eval] at h1 h2 ⊢
    rw [h1 n hn, h2 n hn]
    by_cases h3 : half ≤ n
    · rcases Nat.lt_or_eq_of_le h3 with h4 | h4 <;> simp [h4, h3]
    · have : ¬ half < n ∧ ¬ half = n := ⟨by omega, by omega⟩
      simp [this.1, this.2, h3]

/-- **What the leaf that returns gives.** -/
theorem fn_ret (h : FnPre y D E H C V l half) {p : Ph} {bs : List (BitVec 64 × Nat)} {i r : Nat} {t0 : Tab} {e : Bool} {n : Nat} (hr : Rgs y p bs) (hD : bs[1]? = some (D, 192)) (hlim : p.lim = [(0, 0, 256), (1, 0, 192)] ∨ p.lim = [(0, 0, 288), (1, 0, 192)])
    (hst : stFree none (p.S []) = true) (hS : PSt p bs kf i st.data [] (limbN f) t0 st) (hk : Kept y.m0.dmem st.data.dmem) (hs : SameOutside y.m0.dmem st.data.dmem (scratch y.m0 y.S)) (hdf : st.data.df = false)
    (hrbp : reg st.data .rbp = reg y.m0 .rbp) (hr13 : reg st.data .r13 = reg y.m0 .r13) (hsv : ∀ q ∈ savedV e, q.2.eval (p.envR bs st.data kf r) = reg y.m0 q.1)
    {S : SState} (hc : retC p e n t0 S = true) {st' : MachineState} (hm : Match (p.envR bs st.data kf r) S st'.data) (hpc : st'.pc = Int64.ofBitVec ((Sym.load 0 288 8).eval (p.envR bs st.data kf r))) :
    FnPost y D (padF n f) st' := by
  simp only [retC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  obtain ⟨t, h1, h1'⟩ := any_some h1
  have hb := h.base
  have hfr : bs[0]? = some (rspOf y.m0 - 288#64, 296) := by have := hr.fr; rwa [h.fsz] at this
  have d := didR (ch := fnCh) (L := [(0, 288), (0, 256)]) (W := InRange D 192) hr h.good hS hst hm h2 h3 (by rcases hlim with e | e <;> rw [e] <;> simp) (by
    rcases hlim with e | e <;> rw [e] <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
      intro _ a m hb u h3 h4
      rw [hD] at hb
      cases hb
      unfold InRange
      bv_omega)
  have hT := sameT_den h1' (v := fun g ↦ p.at bs st'.data g) (tab_eqR hS hm h1)
  refine ⟨?_, ?_, fun r hr ↦ ?_, d.df.trans hdf, hk.trans d.kept, fun a ha ↦ (d.same a fun hn ↦ ha ?_).trans (hs a fun hn ↦ ha (.inl hn)), fun i hi c hc ↦ ?_⟩
  · rw [hpc]
    show Int64.ofBitVec ((p.envR bs st.data kf _).load 0 288 8) = _
    rw [load_word (env := p.envR bs st.data kf _) (wfR hS.wf) hfr (by decide)]
    show Int64.ofBitVec (word st.data.dmem (rspOf y.m0 - 288#64 + 288#64)) = Int64.ofBitVec (word y.m0.dmem (rspOf y.m0))
    rw [BitVec.sub_add_cancel]
    congr 1
    refine word_congr fun i hi ↦ hs _ fun hx ↦ ?_
    have := (h.good.scr _).1 hx
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at this
    omega
  · refine (hm.regs .rsp _ h4).trans ?_
    show (p.envR bs st.data kf _).base 0 + BitVec.ofInt 64 296 = _
    rw [Env.base_eq (env := p.envR bs st.data kf _) hfr]
    show rspOf y.m0 - 288#64 + 296#64 = rspOf y.m0 + 8#64
    bv_omega
  · have sv : ∀ q ∈ savedV e, st'.data.regs.get64 q.1 = y.m0.regs.get64 q.1 := fun q hq ↦ (hm.regs _ _ (h5 q hq)).trans (hsv q hq)
    have sv' : ∀ r ∈ ([.rbx, .r12, .r14, .r15] : List Reg64), st'.data.regs.get64 r = y.m0.regs.get64 r := fun r hr ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show r ∈ (savedV e).map (·.1) by cases e <;> exact hr)
      exact sv q hq
    cases r <;> first
      | exact absurd hr (by decide)
      | exact (d.regs .rbp (by simp [fnCh])).trans hrbp
      | exact (d.regs .r13 (by simp [fnCh])).trans hr13
      | exact sv' _ (by simp)
  · rcases hn with hn | ⟨q, hq, h6, h7⟩
    · exact .inr hn
    · rw [h.fsz] at h6 h7
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      refine .inl (h.scr (by omega) ?_)
      rcases hq with rfl | rfl <;> simp only at h7 <;> omega
  · have h6 := hT _ (mem_outT (n := n) hi hc)
    have h7 : p.at bs st'.data (.mem 1 (24 * i + 8 * c)) = limb (padF n f i) c := by
      refine h6.trans ?_
      unfold padF
      split
      · exact den_nm f i hc
      · show (0#64 : BitVec 64) = _
        unfold limb
        interval_cases c <;> rfl
    rw [Ph.at_mem (wf_next hS.wf hm) hD (by omega)] at h7
    exact WAt.of (fun t ht ↦ by
      have := (wf_next hS.wf hm).mapped 1 D 192 hD (24 * i + 8 * c + t) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this) h7

/-- **What the leaf that calls gives**, and the closure's call from there. -/
theorem fn_call (h : FnPre y D E H C V l half) (hcl : Clo y l C half f) {p : Ph} {bs : List (BitVec 64 × Nat)} {i n hi : Nat} {t0 : Tab} (hn : n < half) (hr : Rgs y p bs)
    (hS : PSt p bs kf i st.data [] (limbN f) t0 st) (hk : Kept y.m0.dmem st.data.dmem) (hs : SameOutside y.m0.dmem st.data.dmem (scratch y.m0 y.S)) (hdf : st.data.df = false)
    (hrbp : reg st.data .rbp = reg y.m0 .rbp) (hr13 : reg st.data .r13 = reg y.m0 .r13) {rs : List (Reg64 × Sym)} {S : SState} (hhi : hi ≤ 288) (hc : callC hi n t0 S rs = true)
    (hrs : ∀ q ∈ ([(.rsi, C), (.rbx, D), (.r12, H), (.r14, C), (.r15, (Kraken.label! l).toBitVec)] : List (Reg64 × BitVec 64)), ∃ v, (q.1, v) ∈ rs ∧ v.eval (p.envR bs st.data kf (17 + 10 * n)) = q.2)
    {st1 : MachineState} (hm : Match (p.envR bs st.data kf (17 + 10 * n)) S st1.data) (hpc : st1.pc = Kraken.label! l) (hret : retOf st1.data = Host.addrOf (kf + (17 + 10 * n)))
    (sv : ∀ q ∈ ([(256, .rbx), (264, .r12), (272, .r14), (280, .r15)] : List (Nat × Reg64)), frW y st1.data q.1 = reg y.m0 q.2)
    (cont : ∀ st2, FnSt y kf n D H C l f st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 := by
  simp only [callC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hc
  obtain ⟨⟨h1, h2⟩, h4⟩ := hc
  obtain ⟨t, h1, h1'⟩ := any_some h1
  have hb := h.base
  have hfr : bs[0]? = some (rspOf y.m0 - 288#64, 296) := by have := hr.fr; rwa [h.fsz] at this
  have dk : Kept st.data.dmem st1.data.dmem := hm.kept_ro (wfR hS.wf)
  have df1 : st1.data.df = false := hm.df.trans hdf
  have hT := sameT_den h1' (v := fun g ↦ p.at bs st1.data g) (tab_eqR hS hm h1)
  have ptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (p.envR bs st.data kf (17 + 10 * n)) = rspOf y.m0 - 288#64 + BitVec.ofNat 64 o := fun o ↦ by
    show (p.envR bs st.data kf _).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq (env := p.envR bs st.data kf _) hfr, BitVec.ofInt_natCast]
  have rg : ∀ r v, (r, v) ∈ ([(.rsi, C), (.rbx, D), (.r12, H), (.r14, C), (.r15, (Kraken.label! l).toBitVec)] : List (Reg64 × BitVec 64)) → st1.data.regs.get64 r = v := fun r v hq ↦ by
    obtain ⟨v', h5, h6⟩ := hrs _ hq
    exact (hm.regs _ _ (h4 _ (.inr h5))).trans h6
  have s1 : SameOutside y.m0.dmem st1.data.dmem (scratch y.m0 y.S) := fun a ha ↦ (hm.sameOutside_within (wfR hS.wf) h2 a fun ⟨q, hq, b, m, hq', h6, h7⟩ ↦ ha (by
    obtain rfl := List.mem_singleton.1 hq
    cases Option.some.inj (hfr.symm.trans hq')
    rw [hb.1] at h6 h7
    simp only at h6 h7
    exact h.scr (by omega) (by omega))).trans (hs a ha)
  have sp : rspOf st1.data = rspOf y.m0 - 288#64 := (hm.regs .rsp _ (h4 (.rsp, .ptr 0 0) (.inl (by simp)))).trans ((ptr 0).trans (BitVec.add_zero _))
  refine (hcl n hn st1 hpc ⟨(hm.regs .rdi _ (h4 (.rdi, .ptr 0 8) (.inl (by simp)))).trans (ptr 8), rg .rsi C (by simp), (hm.regs .rdx _ (h4 (.rdx, .lit n) (.inl (by simp)))).trans rfl, sp, df1, hk.trans dk, s1⟩).bind fun st2 c ↦ cont st2 ?_
  have fr : ∀ o, o + 8 ≤ 296 → 32 ≤ o → frW y st2.data o = frW y st1.data o := fun o h6 h7 ↦ word_congr fun i hi ↦ c.same _ fun hx ↦ by
    have e1 : (rspOf y.m0 - 288#64 + 8#64).toNat = (rspOf y.m0).toNat - 288 + 8 := h.frame (o := 8) (by decide)
    have h8 := (NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega)).1 hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.frame (o := o + i) (by omega), e1] at h8
    omega
  refine ⟨c.pc.trans hret, by rw [c.rsp, sp], (c.regs .rbx rfl).trans (rg .rbx D (by simp)), (c.regs .r12 rfl).trans (rg .r12 H (by simp)), (c.regs .r14 rfl).trans (rg .r14 C (by simp)), (c.regs .r15 rfl).trans (rg .r15 _ (by simp)),
    (c.regs .rbp rfl).trans (((hm.regs .rbp _ (h4 (.rbp, .reg .rbp) (.inl (by simp)))).trans rfl).trans hrbp), (c.regs .r13 rfl).trans (((hm.regs .r13 _ (h4 (.r13, .reg .r13) (.inl (by simp)))).trans rfl).trans hr13), c.df.trans df1, (hk.trans dk).trans c.kept, fun a ha ↦ (c.same a fun hx ↦ ha ?_).trans (s1 a ha),
    (fr 256 (by decide) (by decide)).trans (sv (256, .rbx) (by simp)), (fr 264 (by decide) (by decide)).trans (sv (264, .r12) (by simp)), (fr 272 (by decide) (by decide)).trans (sv (272, .r14) (by simp)),
    (fr 280 (by decide) (by decide)).trans (sv (280, .r15) (by simp)), fun i hi c' hc' ↦ ?_, fun c' hc' ↦ (c.val c' hc').word⟩
  · have e1 : (rspOf y.m0 - 288#64 + 8#64).toNat = (rspOf y.m0).toNat - 288 + 8 := h.frame (o := 8) (by decide)
    have h8 := (NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega)).1 hx
    rw [e1] at h8
    exact h.scr (by omega) (by omega)
  · have hh := h.le
    rw [fr _ (by omega) (by omega)]
    have h6 := hT _ (mem_rowT hi hc')
    simp only at h6
    rw [Ph.at_mem (wf_next hS.wf hm) hfr (by omega), den_nm f i hc'] at h6
    exact h6

/-- **From call `j`** to the next one or to the return. -/
theorem fn_turn (hp : Placed fnCode kf) (h : FnPre y D E H C V l half) (hcl : Clo y l C half f) {j : Nat} (hj : j < half) (s : FnSt y kf j D H C l f st)
    (next : ∀ st', j + 1 < half → FnSt y kf (j + 1) D H C l f st' → Eventually (step1 Host.exe) R st') (last : ∀ st', j + 1 = half → FnPost y D (padF half f) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hh := h.le
  have hr := h.rgP
  have hwf := hr.wf h.good s.kept
  have hb := h.base
  have hf0 : (bsF y D H)[0]? = some (rspOf y.m0 - 288#64, 296) := rfl
  have hS : PSt fnP (bsF y D H) kf (17 + 10 * j) st.data [] (limbN f) (slotT j) st := by
    refine hr.start h.good s.kept s.pc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (h.al rfl) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) ?_
    · simp only [fnP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨s.rsp, s.rbx.trans (BitVec.add_zero _).symm, s.r12.trans (BitVec.add_zero _).symm⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi; have hc := List.mem_range.1 hc
        rw [den_nm f i hc, Ph.at_mem hwf hf0 (by omega)]
        exact s.rows i hi c hc
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
        have hc := List.mem_range.1 hc
        rw [den_nm f j hc, Ph.at_mem hwf hf0 (by omega)]
        exact s.row c hc
  have hck := fnChk_ok j (by omega)
  unfold fnChk at hck
  split at hck
  · rename_i c S a c' S' t r hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, k1⟩, k2⟩ := hck
    have hl : ∀ r, (fnP.envR (bsF y D H) st.data kf r).load 2 0 8 = BitVec.ofNat 64 half := fun r ↦ by
      rw [load_word (env := fnP.envR (bsF y D H) st.data kf r) (wfR hwf) (r := 2) (n := 8) rfl (by decide), BitVec.add_zero, ← h.val]
      exact word_congr fun i hi ↦ s.same _ fun hx ↦ (h.good.reads _ (h.cnt.2.2 i hi)).2.1 (ProverAsm.Runtime.BarFix.toRet hx)
    have rd : ∀ o, o + 8 ≤ 296 → (Sym.load 0 o 8).eval (fnP.envR (bsF y D H) st.data kf (17 + 10 * (j + 1))) = frW y st.data o := fun o ho ↦
      load_word (env := fnP.envR (bsF y D H) st.data kf _) (wfR hwf) (r := 0) (n := 296) rfl ho
    refine hS.walkR lift1 hp in_true (17 + 10 * (j + 1)) fnS_ok.1 hw ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
    · have h1 := (h.cnd (n := j + 1) (by omega) (hl _)).symm.trans hcs.1
      have h1 : half ≤ j + 1 := of_decide_eq_true h1
      obtain rfl : half = j + 1 := by omega
      refine last st' rfl (fn_ret h hr rfl (.inl rfl) fnS_ok.1 hS s.kept s.same s.df s.rbp s.r13 (fun q hq ↦ ?_) k1 hm hpc)
      simp only [savedV, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (rd 256 (by decide)).trans s.sbx
      · exact (rd 264 (by decide)).trans s.s12
      · exact (rd 272 (by decide)).trans s.s14
      · exact (rd 280 (by decide)).trans s.s15
    · have h1 := (h.cnd (n := j + 1) (by omega) (hl _)).symm.trans hcs.1
      have h1 : ¬ half ≤ j + 1 := of_decide_eq_false h1
      have hw2 : writesWithin S' [(0, 0, 256)] = true := by
        simp only [callC, Bool.and_eq_true] at k2
        exact k2.1.2
      have out : ∀ o, 256 ≤ o → o + 8 ≤ 288 → frW y st'.data o = frW y st.data o := fun o h6 h7 ↦ word_congr fun i hi ↦ by
        refine (hm.sameOutside_within (wfR hwf) hw2) _ fun ⟨q, hq, a, n, hq', h8, h9⟩ ↦ ?_
        obtain rfl := List.mem_singleton.1 hq
        cases Option.some.inj (hf0.symm.trans hq')
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.frame (by omega), hb.1] at h9
        simp only at h9
        omega
      refine fn_call h hcl (by omega) hr hS s.kept s.same s.df s.rbp s.r13 (by decide) k2 (fun q hq ↦ ?_) hm ?_ hpc.2 (fun q hq ↦ ?_) fun st2 s2 ↦ next st2 (by omega) s2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact ⟨.reg .r14, by simp, s.r14⟩
        · exact ⟨.ptr 1 0, by simp, BitVec.add_zero D⟩
        · exact ⟨.ptr 2 0, by simp, BitVec.add_zero H⟩
        · exact ⟨.reg .r14, by simp, s.r14⟩
        · exact ⟨.reg .r15, by simp, s.r15⟩
      · refine hpc.1.trans ((congrArg Int64.ofBitVec (show _ = _ from s.r15)).trans ?_)
        rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (out 256 (by decide) (by decide)).trans s.sbx
        · exact (out 264 (by decide) (by decide)).trans s.s12
        · exact (out 272 (by decide) (by decide)).trans s.s14
        · exact (out 280 (by decide) (by decide)).trans s.s15
  · cases hck

theorem fn_loop (hp : Placed fnCode kf) (h : FnPre y D E H C V l half) (hcl : Clo y l C half f) (last : ∀ st', FnPost y D (padF half f) st' → Eventually (step1 Host.exe) R st') :
    ∀ q j st, j + q + 1 = half → FnSt y kf j D H C l f st → Eventually (step1 Host.exe) R st := by
  intro q
  induction q with
  | zero => exact fun j st hj s ↦ fn_turn hp h hcl (by omega) s (fun _ hl ↦ by omega) fun st' _ ↦ last st'
  | succ q ih => exact fun j st hj s ↦ fn_turn hp h hcl (by omega) s (fun st' _ ↦ ih (j + 1) st' (by omega)) fun _ hl ↦ by omega

/-- **`array::try_from_fn`**, placed at `kf`, from its entry `y.m0`. -/
theorem from_fn (hp : Placed fnCode kf) (h : FnPre y D E H C V l half) (hcl : Clo y l C half f) : Eventually (step1 Host.exe) (FnPost y D (padF half f)) ⟨y.m0, Host.addrOf (kf + 0)⟩ := by
  let st : MachineState := ⟨y.m0, Host.addrOf (kf + 0)⟩
  have hr := h.rgE
  have hwf := hr.wf h.good (d := y.m0) (Kept.refl _)
  have hb := h.base
  let bs := bsF y D H ++ [(E, 24), (V, 8)]
  have hf0 : bs[0]? = some (rspOf y.m0 - 288#64, 296) := rfl
  have hS : PSt fnE bs kf 0 y.m0 [] (limbN f) [] st := by
    refine hr.start (st := st) (vl := []) (tab := []) h.good (Kept.refl _) rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (h.al rfl) (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [fnE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, h.rdi.trans (BitVec.add_zero _).symm, h.rsi.trans (BitVec.add_zero _).symm⟩
      show rspOf y.m0 = rspOf y.m0 - 288#64 + 288#64
      exact (BitVec.sub_add_cancel _ _).symm
    · simp only [fnE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · refine (h.wH i hi).trans ?_
        show some (Sym.byteOf H i) = some (Sym.byteOf (H + 0#64) i)
        rw [BitVec.add_zero]
      · refine (h.wV i hi).trans ?_
        show some (Sym.byteOf (V - 40#64) i) = some (Sym.byteOf (V + BitVec.ofInt 64 (-40)) i)
        rw [show BitVec.ofInt 64 (-40) = -40#64 from rfl, BitVec.sub_eq_add_neg]
  have hck := fnChk0_ok
  unfold fnChk0 at hck
  split at hck
  · rename_i c S a c' S' t r hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, k1⟩, k2⟩, k3⟩ := hck
    have hl : (fnE.envR bs y.m0 kf 17).load 2 0 8 = BitVec.ofNat 64 half := by
      rw [load_word (env := fnE.envR bs y.m0 kf 17) (wfR hwf) (r := 2) (b := H) (n := 8) rfl (by decide), BitVec.add_zero, ← h.val]
      rfl
    have eC : (Sym.load 3 8 8).eval (fnE.envR bs y.m0 kf 17) = C :=
      (load_word (env := fnE.envR bs y.m0 kf 17) (wfR hwf) (r := 3) (b := E) (n := 24) rfl (by decide)).trans h.wC.word
    have eV : (Sym.load 4 0 8).eval (fnE.envR bs y.m0 kf 17) = (Kraken.label! l).toBitVec := by
      refine (load_word (env := fnE.envR bs y.m0 kf 17) (wfR hwf) (r := 4) (b := V) (n := 8) rfl (by decide)).trans ?_
      rw [BitVec.add_zero]
      exact h.clo
    refine hS.walkR lift1 hp in_true 17 fnS_ok.2 hw ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
    · have h1 := (h.cnd (n := 0) (by decide) hl).symm.trans hcs.1
      have h1 : half ≤ 0 := of_decide_eq_true h1
      obtain rfl : half = 0 := by omega
      refine .done _ (fn_ret h hr rfl (.inr rfl) fnS_ok.2 hS (Kept.refl _) (SameOutside.refl _ _) h.good.df rfl rfl (fun q hq ↦ ?_) k1 hm hpc)
      simp only [savedV, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    · have h1 := (h.cnd (n := 0) (by decide) hl).symm.trans hcs.1
      have h1 : ¬ half ≤ 0 := of_decide_eq_false h1
      refine fn_call h hcl (n := 0) (by omega) hr hS (Kept.refl _) (SameOutside.refl _ _) h.good.df rfl rfl (by decide) k2 (fun q hq ↦ ?_) hm ?_ hpc.2 (fun q hq ↦ ?_)
        fun st2 s2 ↦ fn_loop hp h hcl (fun _ hP ↦ .done _ hP) (half - 1) 0 st2 (by omega) s2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact ⟨.load 3 8 8, by simp, eC⟩
        · exact ⟨.ptr 1 0, by simp, BitVec.add_zero D⟩
        · exact ⟨.ptr 2 0, by simp, BitVec.add_zero H⟩
        · exact ⟨.load 3 8 8, by simp, eC⟩
        · exact ⟨.load 4 0 8, by simp, eV⟩
      · refine hpc.1.trans ((congrArg Int64.ofBitVec eV).trans ?_)
        rfl
      · have h6 := of_decide_eq_true (List.all_eq_true.1 k3 q hq)
        have h7 := sym_eqR (bs := bs) hwf hm h6
        have h8 : q.1 + 8 ≤ 296 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        rw [Ph.at_mem (wf_next hwf hm) hf0 h8] at h7
        exact h7
  · cases hck

end

end ProverAsm.Bus.X64.Table.Small
