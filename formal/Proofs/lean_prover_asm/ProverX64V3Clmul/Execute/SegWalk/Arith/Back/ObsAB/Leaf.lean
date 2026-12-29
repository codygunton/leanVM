module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: a leaf of the observes

What every leaf of `written(a)`, `written(b)`'s walks needs, generic in the cut:

- `AtP.step`: a leaf at the next cut, its facts given the leaf's RSP, direction flag and the
  registers R12, RBP kept;
- `gOf_var`, `gh_of`, `gC_var`, `gh_call`: the ghosts an edge does not give;
- `AtP.reg_eq`, `AtP.rsp`: a cut's kept registers and RSP;
- `leaf_same`, `leaf_kept`: a leaf's memory;
- `fresh_le`, `fresh_3`: a cut's new region;
- `MulMid.held`, `segWords`: the segment's machine at a cut and the segment's words.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## Ghosts -/

section
variable [Kraken.Labels]

theorem gOf_var {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

theorem gC_var {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {env : Env} {d2 : MachineData} {j : Nat} (h1 : (exOf res resM).contains j = false)
    (h2 : σ.lookup j = none) : gC σ res resM env d2 j = env.vars j := by
  rw [gC_gok σ res resM env d2 j h1]
  simp only [sv, h2, Option.getD_none]
  rfl

end

variable [Host] {k : Nat} {r : PC} {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

@[simp] theorem envAt_vars (B : Cut2) (g : Nat → BitVec 64) (d : MachineData) :
    (B.envAt k g d).vars = g := rfl

theorem gh_of (hg : r.Gh g) {σ : List (Nat × Sym)} {d : MachineData}
    (h : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none) :
    r.Gh (gOf σ (A.envAt k g d)) :=
  ⟨by rw [gOf_var h.1]; exact hg.base, by rw [gOf_var h.2.1]; exact hg.sa,
    by rw [gOf_var h.2.2.1]; exact hg.aa, by rw [gOf_var h.2.2.2]; exact hg.ab, hg.al⟩

theorem gh_call (hg : r.Gh g) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {d d2 : MachineData}
    (h1 : (exOf res resM).contains 17 = false ∧ (exOf res resM).contains 20 = false ∧
      (exOf res resM).contains 56 = false ∧ (exOf res resM).contains 57 = false)
    (h : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none) :
    r.Gh (gC σ res resM (A.envAt k g d) d2) :=
  ⟨by rw [gC_var h1.1 h.1]; exact hg.base, by rw [gC_var h1.2.1 h.2.1]; exact hg.sa,
    by rw [gC_var h1.2.2.1 h.2.2.1]; exact hg.aa, by rw [gC_var h1.2.2.2 h.2.2.2]; exact hg.ab,
    hg.al⟩

/-! ## A cut's machine -/

theorem AtP.withQ (hA : AtP k r B Q g st) (h : Q' g st.data) : AtP k r B Q' g st :=
  { hA with p := h }

/-- A register the cut keeps as its ghost is the entry's. -/
theorem AtP.reg_eq (hA : AtP k r B Q g st) {q : Reg64} (hS : B.S.reg q = some (.var q.idx)) :
    reg st.data q = reg r.m q :=
  (hA.m.regs q _ hS).trans (hA.fixed.regs q)

theorem AtP.rsp (hA : AtP k r B Q g st) {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    (hg : r.Gh g) (hS : B.S.reg .rsp = some (.ptr 0 8)) : rspOf st.data = r.c.R :=
  leaf_rsp hrs hg hA.m hS

/-- The cell `aa`'s low `u32`, in R12's ghost. -/
theorem lo_aa (P : r.Pre) (hA : AtP k r B Q g st) : Lo32 (g 12) r.aa := by
  unfold Lo32
  rw [show g 12 = reg r.m .r12 from hA.fixed.regs .r12]
  exact P.pre.r12

/-- The cell `ab`'s low `u32`, in RBP's ghost. -/
theorem lo_ab (P : r.Pre) (hA : AtP k r B Q g st) : Lo32 (g 7) r.ab := by
  unfold Lo32
  rw [show g 7 = reg r.m .rbp from hA.fixed.regs .rbp]
  exact P.pre.rbp

/-! ## A leaf's memory -/

theorem leaf_same (hA : AtP k r A Q g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) :
    SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) :=
  hm.sameOutside_within hA.wf hw

theorem leaf_kept' (hA : AtP k r A Q g st) (hm : Match (A.envAt k g st.data) S st'.data) :
    Kept st.data.dmem st'.data.dmem :=
  hm.kept_ro hA.wf

/-- A leaf that writes nothing keeps memory. -/
theorem leaf_none (hA : AtP k r A Q g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hw : writesWithin S [] = true) : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p :=
  fun p ↦ leaf_same hA hm hw p fun ⟨_, hq, _⟩ ↦ by cases hq

/-! ## A cut's bounds -/

/-- **A cut's bounds hold**: `160(%rsp)` is 16-aligned. -/
theorem bounds_ok {B : Cut2} {more : List (Nat × Nat)} (hBk : CutOk B more) {g' : Nat → BitVec 64}
    (hg : r.Gh g') {d : MachineData} :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  intro q hq
  rw [hBk.bounds q hq]
  show ((B.envAt k g' d).base 0 + BitVec.ofInt 64 (168 : Nat) &&& BitVec.ofNat 64 15).toNat < 1
  rw [PC.base0 hBk.rs hg, BitVec.ofInt_natCast, BitVec.toNat_and, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  have := hg.al
  have := r.c.R.isLt
  omega

/-! ## A leaf at the next cut -/

/-- **A leaf at a cut** of the piece's, its facts `Q'` given the leaf's RSP `R`, its direction
flag and R12, RBP the cut's. -/
theorem AtP.step (hA : AtP k r A Q g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true)
    {moreA more : List (Nat × Nat)} (hAk : CutOk A moreA) (hBk : CutOk B more)
    (hfr : ∀ q, p ≤ q → ∀ b n, (B.regions (gOf σ (A.envAt k g st.data)))[q]? = some (b, n) →
      Mapped st'.data.dmem b n ∧ NoWrap b n ∧
      ∀ q2 b2 n2, q2 ≠ q → (B.regions (gOf σ (A.envAt k g st.data)))[q2]? = some (b2, n2) →
        (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hg' : r.Gh (gOf σ (A.envAt k g st.data)))
    (hQ : rspOf st'.data = r.c.R → st'.data.df = st.data.df →
      reg st'.data .r12 = reg st.data .r12 → reg st'.data .rbp = reg st.data .rbp →
      reg st'.data .r15 = reg st.data .r15 →
      Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    AtP k r B Q' (gOf σ (A.envAt k g st.data)) st' := by
  have hB := AtP.next (Q' := fun _ _ ↦ True) hA hm hpc hok hfr hal (bounds_ok hBk hg') trivial
  refine hB.withQ (hQ (hB.rsp hBk.rs hg' hBk.rsp) hm.df ?_ ?_ ?_)
  · exact (hB.reg_eq (q := .r12) hBk.r12).trans (hA.reg_eq (q := .r12) hAk.r12).symm
  · exact (hB.reg_eq (q := .rbp) hBk.rbp).trans (hA.reg_eq (q := .rbp) hAk.rbp).symm
  · exact (hB.reg_eq (q := .r15) hBk.r15).trans (hA.reg_eq (q := .r15) hAk.r15).symm

/-! ## A cut's new region -/

omit [Host] in
/-- No region past `p`. -/
theorem fresh_le {d : MachineData} {g' : Nat → BitVec 64} {p : Nat} (h : B.rs.length ≤ p) :
    ∀ q, p ≤ q → ∀ b n, (B.regions g')[q]? = some (b, n) →
      Mapped d.dmem b n ∧ NoWrap b n ∧
      ∀ q2 b2 n2, q2 ≠ q → (B.regions g')[q2]? = some (b2, n2) →
        (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n b2 n2 := by
  intro q hq b n hb
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

omit [Host] in
/-- **A cut's third region**, at the ghost `j`: data memory, not wrapping, apart from the frame
and the segment. -/
theorem fresh_3 {d : MachineData} {g' : Nat → BitVec 64} {j n : Nat}
    (hrs : B.rs = rsFS ++ [(j, n)]) (hg : r.Gh g') (hmap : Mapped d.dmem (g' j) n)
    (hnw : NoWrap (g' j) n) (hF : Apart (r.c.R - 8#64) 2808 (g' j) n)
    (hS : Apart r.c.sa 272 (g' j) n) :
    ∀ q, 2 ≤ q → ∀ b n', (B.regions g')[q]? = some (b, n') →
      Mapped d.dmem b n' ∧ NoWrap b n' ∧
      ∀ q2 b2 n2, q2 ≠ q → (B.regions g')[q2]? = some (b2, n2) →
        (q ∉ B.ro ∨ q2 ∉ B.ro) → Apart b n' b2 n2 := by
  have hreg : B.regions g' = [(r.c.R - 8#64, 2808), (r.c.sa, 272), (g' j, n)] := by
    simp [Cut.regions, hrs, rsFS, hg.base, hg.sa]
  intro q hq b n' hb
  rw [hreg] at hb
  have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp hb).1
  obtain rfl : q = 2 := by omega
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨hmap, hnw, fun q2 b2 n2 hne h2 _ ↦ ?_⟩
  rw [hreg] at h2
  have hq2 : q2 < 3 := (List.getElem?_eq_some_iff.mp h2).1
  rcases (show q2 = 0 ∨ q2 = 1 by omega) with rfl | rfl <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  · exact hF.symm
  · exact hS.symm

/-- A cut's third region's base. -/
theorem base2 {j n : Nat} (hrs : B.rs = rsFS ++ [(j, n)]) {g : Nat → BitVec 64}
    {d : MachineData} : (B.envAt k g d).base 2 = g j :=
  Env.base_eq (n := n) (by simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsFS])

/-! ## The segment's machine at a cut -/

section
variable {c : OpCtx} {aa ab ac : Nat} {s : SegMem GPow} {m : MachineData}

/-- **The segment's machine at a cut** of `MulMid`: held, the frame apart from it. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Arith.Back.MulMid.held (M : MulMid c aa ab ac s m) :
    ∃ σ1 h1 tb1, SegHeld σ1 m.dmem c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 ∧
      FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 := by
  obtain ⟨σ1, h1, tb1, -, -, hOn, hF, -⟩ := M.step
  exact ⟨σ1, h1, tb1, hOn.held, hF⟩

omit [Host] in
/-- **The segment's words**: the page table and its length, the own ranges, the next segment's
range, the events' capacity, pointer and length. -/
theorem segWords [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    WordAt d (sa + 72#64) 8 pgt.toNat ∧ WordAt d (sa + 80#64) 8 n ∧
      WordAt d (sa + 224#64) 4 s.seg.own.1.1 ∧ WordAt d (sa + 228#64) 4 s.seg.own.1.2 ∧
      WordAt d (sa + 232#64) 4 s.seg.own.2.1 ∧ WordAt d (sa + 236#64) 4 s.seg.own.2.2 ∧
      WordAt d (sa + 240#64) 4 s.seg.next.1 ∧ WordAt d (sa + 244#64) 4 s.seg.next.2 ∧
      WordAt d sa 8 h.x.events.cap.toNat ∧ WordAt d (sa + 8#64) 8 h.x.events.ptr.toNat ∧
      WordAt d (sa + 16#64) 8 s.seg.events.size ∧ s.seg.events.size ≤ h.x.events.cap.toNat :=
  have F := H.full
  ⟨F.pages.1, F.pages.2, F.seg.own.1, F.seg.own.2.1, F.seg.own.2.2.1, F.seg.own.2.2.2,
    F.seg.next.1, F.seg.next.2, F.seg.events.1, F.seg.events.2.1, F.seg.events.2.2.1,
    F.seg.events.2.2.2⟩

end

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
