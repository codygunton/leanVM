module

public import ProverAsm.Whir.Rec.Sparse.FillPass
public import ProverAsm.Whir.Rec.Sparse.Nonzeros
import ProverX64V3Clmul.Whir.FillStrips.Base
import ProverAsm.Heavy

/-!
# The sparse arm: from its start to the filled first pass (x86-64)

`to_filled`: from directive 4652 to 5105. Each element of the first pass's buffer whose window holds a nonzero is the model's. A run ends before at a refused allocation: one of the code's calls, or one of the first pass's claims.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Contract.Sort
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.FillStrips
open ProverAsm.Whir.Open (itAt)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 4652 to 5105. -/
def wroteF : List (Nat × Nat) := wroteA ++ frOf limF ++ frOf limH ++ frOf limI ++ frOf limK ++ frOf limL ++ [(48, 52), (16, 24)]

/-- The words of the frame after the first pass, besides `nums`. -/
def fillNums (μ ρ n : Nat) (o p v : BitVec 64) : List (Nat × Nat) :=
  [(608, n), (616, p.toNat), (624, n), (200, μ + ρ - 10), (1912, 10), (376, 2 ^ (μ + ρ - 10)), (384, o.toNat), (392, 2 ^ (μ + ρ - 10)), (336, 2 ^ (μ + ρ)), (344, v.toNat), (352, 2 ^ (μ + ρ)), (952, v.toNat)]

/-- The blocks that the arm holds after the first pass, besides those of its caller. -/
def fillOwn (μ ρ n : Nat) (o p ev tb v : BitVec 64) : List (BitVec 64 × Nat) :=
  [(v, 24 * 2 ^ (μ + ρ)), (o, 2 ^ (μ + ρ - 10)), (p, 32 * n), (ev, 8 * (nttEvals (μ + ρ)).length), (tb, tableBytes * (μ + ρ))]

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sd Q : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k kf : Nat} {st s0 : MachineState} {R : MachineState → Prop} {μ ρ n : Nat} {qp vp : BitVec 64} {qc vc : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The first half of the sparse arm.** `nz`: the pairs of a query and its weight, in the order of the draws. -/
theorem to_filled (C : Cx k rt S σ T pool wp tb cell sc taken a.ps m0) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim)) (halloc : RustAllocSpec rt Sr) (hz : RustAllocZeroedSpec rt Sr) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeESpec rt Sr)
    (hSr : Sr + (recFrame + 8) ≤ S) (hpf : Placed ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure1.code kf) (hsortC : SortUsizeIn rt Q) (hb : 1136 + rt.budget ≤ Sd) (hQ : 1136 + Q ≤ Sd) (hS : Sd + 768 + recFrame ≤ S)
    (hT0 : 0 < T) (hT : T < 2 ^ 62) (hd : DrainSpecMachine rt Sd cell sc.off) (hlib : LoneLib rt (sc.tbs 0)) (hhole : HoleOff rt)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data) (hμ : 12 ≤ μ) (hρ : μ + ρ ≤ 27) (hn : 21 ≤ n) (hn' : n < 2 ^ 20)
    (hq : (qp, qc) ∈ own ∧ 8 * n ≤ qc) (hv : (vp, vc) ∈ own ∧ 24 * n ≤ vc) (hne : (qp, qc) ≠ (vp, vc)) {nz : List (Nat × E)} (hl : nz.length = n) (hlt : ∀ pv ∈ nz, pv.1 < 2 ^ (μ + ρ)) (hX : Has n (posW nz) qp st.data) (hV : Has (3 * n) (valW nz) vp st.data)
    (ws : Ws m0 [(720, 63 - μ), (168, n), (200, qp.toNat), (40, vp.toNat)] st.data) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (μ + ρ)) (r15 : reg st.data .r15 = BitVec.ofNat 64 ρ)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)) (r13 : reg st.data .r13 = 1) (r14 : reg st.data .r14 = BitVec.ofNat 64 n) (hpc : st.pc = Host.addrOf (k + 4652)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st') (stopped : ∀ st', ClaimNull (fillCalls kf) st' → Reaches s0 st' → R st')
    (cont : ∀ st' σ'' l2 o p ev tb' v ys, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ'' l2 (fillOwn μ ρ n o p ev tb' v ++ own) wroteF st'.data → Ws m0 (nums μ ρ ++ fillNums μ ρ n o p v) st'.data →
      NttAt st'.data.dmem (fr m0 1168) ev tb' (μ + ρ) → ElemsAt UsizeEAt 32 st'.data.dmem p ys → ys.Perm nz → ys.Pairwise (fun x y ↦ x.1 ≤ y.1) → MarksAt st'.data.dmem o (2 ^ (μ + ρ - 10)) ys →
      (∀ u < 2 ^ (μ + ρ), marked ys ((fillD μ ρ ys).winOf u) = true → BytesAt st'.data.dmem (v + BitVec.ofNat 64 (24 * u)) ((fillD μ ρ ys).new u).toBytes) → reg st'.data .r12 = BitVec.ofNat 64 (μ + ρ) → st'.pc = Host.addrOf (k + 5105) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  refine to_sorted C hE hI hstd halloc hsort hSr hk hμ hρ hn hn' hq hv hne hl hX hV ws rbx r15 r12 r13 r14 hpc hr stop fun s1 σ1 ev tb' p ys hM1 W1 ntt1 hys hperm hsrt r131 hpc1 hr1 ↦ ?_
  have hyl : ys.length = n := hperm.length_eq.trans hl
  have hylt : ∀ pv ∈ ys, pv.1 < 2 ^ (μ + ρ) := fun pv h ↦ hlt pv (hperm.mem_iff.mp h)
  have i1 : ∀ b ∈ own, b ∈ (p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  refine marks_set (D := μ + ρ) C hz hSr hM1 i1 List.mem_cons_self hyl (by omega) hn' ⟨by omega, hρ⟩ hys hylt (W1.sub (by simp [nums])) r131 hpc1 hr1 stop fun s2 σ2 o hM2 f2 o2 hno2 W2 hm2 r132 r122 hpc2 hr2 ↦ ?_
  have W2' : Ws m0 (nums μ ρ ++ [(608, n), (616, p.toNat), (624, n)] ++ [(200, μ + ρ - 10), (1912, 10), (376, 2 ^ (μ + ρ - 10)), (384, o.toNat), (392, 2 ^ (μ + ρ - 10))]) s2.data := (W1.keep f2 rfl).append W2
  refine stage_taken (D := μ + ρ) (N := 2 ^ (μ + ρ - 10)) C halloc hSr hM2 hρ (Nat.pow_lt_pow_right (by decide) (by omega)) (W2'.sub (by simp [nums])) r132 r122 hpc2 hr2 stop fun s3 σ3 v hM3 f3 o3 hno3 _ W3 E3 _ r143 r123 hpc3 hr3 ↦ ?_
  have W3' : Ws m0 (nums μ ρ ++ fillNums μ ρ n o p v) s3.data := ((W2'.keep f3 rfl).append W3).sub (by simp [nums, fillNums])
  have e : (fillD μ ρ ys).dim = μ + ρ := by show ρ + (μ - 10) + 10 = _; omega
  have ew : (fillD μ ρ ys).wins = 2 ^ (μ + ρ - 10) := by show 2 ^ (ρ + (μ - 10)) = _; congr 1; omega
  have hpos : (0 : Nat) < 2 ^ (μ + ρ - 10) := Nat.two_pow_pos _
  have m2 : ∀ b ∈ (p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own, b ∈ (o, 2 ^ (μ + ρ - 10)) :: (p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := fun b hb ↦ List.mem_cons_of_mem _ hb
  have hne3 : ∀ b ∈ (o, 2 ^ (μ + ρ - 10)) :: (p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own, b.1 ≠ v := fun b hb he ↦ by
    have l1 := ProverAsm.Whir.Open.own_live hM3.kept (List.mem_cons_of_mem _ hb)
    have l2 := ProverAsm.Whir.Open.own_live hM3.kept (List.mem_cons_self (a := (v, 24 * 2 ^ (μ + ρ))))
    have q1 : InRange b.1 b.2 b.1 := ProverAsm.Runtime.inRange_self l1.2.2.2.2.1
    have q2 : InRange v (24 * 2 ^ (μ + ρ)) b.1 := he ▸ ProverAsm.Runtime.inRange_self l2.2.2.2.2.1
    exact hno3 (ProverAsm.Whir.Open.own_eq hM3.kept (List.mem_cons_of_mem _ hb) List.mem_cons_self q1 q2 ▸ hb)
  have hh : FillHeld ((v, 24 * 2 ^ (μ + ρ)) :: (o, 2 ^ (μ + ρ - 10)) :: (p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own) (fillD μ ρ ys) o p ev tb' v := by
    have hnz : (fillD μ ρ ys).nz.length = n := hyl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ew]; simp
    · rw [hnz]; simp
    · rw [e]; simp
    · rw [e]; simp
    · rw [e]; simp
    · exact (hne3 (o, 2 ^ (μ + ρ - 10)) (by simp)).symm
    · exact (hne3 (p, 32 * n) (by simp)).symm
    · exact (hne3 (ev, 8 * (nttEvals (μ + ρ)).length) (by simp)).symm
    · exact (hne3 (tb', tableBytes * (μ + ρ)) (by simp)).symm
  have hfit := fillD_fit hμ hρ hsrt hylt
  -- The data at the cut.
  have hys2 : ElemsAt UsizeEAt 32 s2.data.dmem p ys := elems_keep hys o2 List.mem_cons_self (Nat.le_of_eq (by rw [hyl]))
  have hys3 : ElemsAt UsizeEAt 32 s3.data.dmem p ys := elems_keep hys2 o3 (m2 _ List.mem_cons_self) (Nat.le_of_eq (by rw [hyl]))
  have hm3 : MarksAt s3.data.dmem o (2 ^ (μ + ρ - 10)) ys := marks_keep hm2 o3 List.mem_cons_self
  have n2 := ntt_keep ntt1 f2 o2 (by simp) (by simp) (by decide +kernel) (by decide)
  have n3 := ntt_keep n2 f3 o3 (by simp) (by simp) (by decide +kernel) (by decide)
  have src : FillSrc (fillA m0 o p ev tb' v) (fillD μ ρ ys) s3.data.dmem := by
    have ek : 2 ^ (fillD μ ρ ys).k = 2 ^ (μ - 10) := rfl
    have ek2 : 2 ^ (μ - 10) * 1024 = 2 ^ μ := by rw [show 1024 = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
    refine fill_src hE hI C.home (by omega) hM3.kept hfit.occ (fun w hw ↦ ?_) E3 (occ_bytes (by rw [show ρ + (μ - 10) = μ + ρ - 10 by omega]; exact hm3)) (nz_bytes hys3) (e.symm ▸ n3)
    refine W3' w ?_
    rw [fillWs, ew, e, ek, ek2, show (fillD μ ρ ys).nz.length = n from hyl] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nums, fillNums]
  have w83 : FrWord m0 8 (itAt tb).toNat s3.data := hM3.frame.frWord w8 (by decide +kernel) (by decide)
  refine first_pass (own2 := (o, 2 ^ (μ + ρ - 10)) :: (p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own) hE hI C.home C.args C.placed hpf hsortC hb hQ hS hT0 hT hd hlib hhole hM3 hh hfit src
    (fun b hb ↦ m2 b (i1 b hb)) (fun b hb ↦ List.mem_cons_of_mem _ hb) hne3 (by rw [ew]; exact r143) w83 hpc3 hr3 stopped fun s4 σ4 l4 hM4 f4 o4 hnew r124 hpc4 hr4 ↦ ?_
  rw [e] at hnew
  refine cont s4 σ4 l4 o p ev tb' v ys hM4 (W3'.keep f4 rfl) (ntt_keep n3 f4 o4 (by simp) (by simp) (by decide +kernel) (by decide)) (elems_keep hys3 o4 (m2 _ List.mem_cons_self) (Nat.le_of_eq (by rw [hyl]))) hperm hsrt (marks_keep hm3 o4 List.mem_cons_self)
    (fun u hu hmk ↦ hnew u hu ?_) (r124.trans r123) hpc4 hr4
  have hw : (fillD μ ρ ys).winOf u < 2 ^ (ρ + (μ - 10)) := winOf_lt (e.symm ▸ hu)
  rw [(fillD_occ μ ρ ys).2 _ hw]
  exact hmk

end

#guard_axioms to_filled

end

end ProverAsm.Whir.Rec.Sparse
