module

public import ProverAsm.Whir.Rec.Sparse.Start
public import ProverAsm.Whir.Rec.Sparse.Sorted
import ProverX64V3Clmul.Whir.FillStrips.Dim
import ProverAsm.Heavy

/-!
# The sparse arm: its sorted nonzeros (x86-64)

`to_sorted`: from directive 4652 to 4870, where the pairs of a query and its weight are in the `Vec` at `608(%rsp)`, sorted by the query. `queries_many`: the first level of a ladder, the only one that takes this arm, has 21 queries or more, so the
inline insertion sort has no run.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Contract.Sort
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverX64V3Clmul.Whir.Open (Has)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The first level's number of queries is between 21 and `2 ^ 20`, at a rate of at least `1 / 8`. -/
def manyOk (μ ρ : Nat) : Bool := match Whir.ladder μ ρ with
  | none => true
  | some ls => (ls[0]?).all fun l ↦ !decide (l.logInvRate ≤ 3) || decide (21 ≤ l.queries) && decide (l.queries < 2 ^ 20)

end

public section

theorem manyOk_all : ∀ μ < 31, ∀ ρ < 5, manyOk μ ρ = true := by decide +kernel

theorem queries_many {μ ρ : Nat} {ls : List Whir.Level} (h : Whir.ladder μ ρ = some ls) {l : Whir.Level} (hl : ls[0]? = some l) (hr : l.logInvRate ≤ 3) : 21 ≤ l.queries ∧ l.queries < 2 ^ 20 := by
  have ha : Whir.Admissible μ ρ := by
    unfold Whir.ladder at h
    split at h
    · assumption
    · cases h
  obtain ⟨-, h2, -, h4⟩ := ha
  have h2 : μ ≤ 30 := h2
  have hk := manyOk_all μ (by omega) ρ (by omega)
  simp only [manyOk, h] at hk
  simpa only [hl, Option.all_some, hr, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] using hk

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop} {μ ρ n : Nat} {qp vp : BitVec 64} {qc vc : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **To the sorted nonzeros.** `nz`: the pairs of a query and its weight, in the order of the draws. -/
theorem to_sorted (C : Cx k rt S σ T pool wp tb cell sc taken a.ps m0) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim)) (halloc : RustAllocSpec rt Sr) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeESpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data) (hμ : 12 ≤ μ) (hρ : μ + ρ ≤ 27) (hn : 21 ≤ n) (hn' : n < 2 ^ 20)
    (hq : (qp, qc) ∈ own ∧ 8 * n ≤ qc) (hv : (vp, vc) ∈ own ∧ 24 * n ≤ vc) (hne : (qp, qc) ≠ (vp, vc)) {nz : List (Nat × E)} (hl : nz.length = n) (hX : Has n (posW nz) qp st.data) (hV : Has (3 * n) (valW nz) vp st.data)
    (ws : Ws m0 [(720, 63 - μ), (168, n), (200, qp.toNat), (40, vp.toNat)] st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (μ + ρ)) (r15 : reg st.data .r15 = BitVec.ofNat 64 ρ)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)) (r13 : reg st.data .r13 = 1) (r14 : reg st.data .r14 = BitVec.ofNat 64 n) (hpc : st.pc = Host.addrOf (k + 4652)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' ev tb' p ys, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ'' lines ((p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own) (wroteA ++ frOf limF) st'.data →
      Ws m0 (nums μ ρ ++ [(608, n), (616, p.toNat), (624, n)]) st'.data → NttAt st'.data.dmem (fr m0 1168) ev tb' (μ + ρ) → ElemsAt UsizeEAt 32 st'.data.dmem p ys → ys.Perm nz → ys.Pairwise (fun x y ↦ x.1 ≤ y.1) →
      reg st'.data .r13 = 1 → st'.pc = Host.addrOf (k + 4870) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine to_pairs C hE hI hstd halloc hSr hk hμ hρ (by omega) hn' ws rbx r15 r12 r13 r14 hpc hr stop fun s1 σ1 ev tb' p hM1 N1 ntt1 hno _ rax rcx rdx rsi rdi r9 r151 hpc1 hr1 ↦ ?_
  have inc : ∀ b ∈ own, b ∈ (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have m1 : (ev, 8 * (nttEvals (μ + ρ)).length) ∈ (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := List.mem_cons_self
  have m2 : (tb', tableBytes * (μ + ρ)) ∈ (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := List.mem_cons_of_mem _ List.mem_cons_self
  have ws1 : Ws m0 [(40, vp.toNat), (200, qp.toNat)] s1.data := (ws.sub fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with rfl | rfl <;> simp).keep hM1.frame rfl
  have b2 : 8 * (3 * n) ≤ (vp, vc).2 := by have := hv.2; show 8 * (3 * n) ≤ vc; omega
  have I : CopyIn own ((ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own) ((p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own) s1.data qp vp p qc vc n (posW nz) (valW nz) :=
    ⟨inc, fun _ hb ↦ List.mem_cons_of_mem _ hb, ⟨inc _ hq.1, hq.2⟩, ⟨inc _ hv.1, hv.2⟩, ⟨List.mem_cons_self, hno⟩, hne, has_keep (b := (qp, qc)) hX hM1.same hq.1 hq.2, has_keep (b := (vp, vc)) hV hM1.same hv.1 b2⟩
  refine pairs_written C I ws1 hn' (fun s2 hM2 sk2 hP2 rax2 r152 hpc2 hr2 ↦ ?_) (n / 2) (j := 0) (by omega) (by omega) ⟨hM1, .refl, fun _ h ↦ absurd h (Nat.not_lt_zero _), rax, rcx, r151⟩ rdx
    (rsi.trans (congrArg (· + BitVec.ofNat 64 40) (BitVec.add_zero p).symm)) (rdi.trans (BitVec.add_zero vp).symm) r9 hpc1 hr1
  refine pairs_sorted C hsort hSr hM2 I.h12 I.h2 I.p.1 I.p.2 hl hn hn' hP2 rax2 r152 hpc2 hr2 fun s3 σ3 ys hM3 f3 o3 W3 hys hperm hsrt r133 hpc3 hr3 ↦ ?_
  exact cont s3 σ3 ev tb' p ys hM3 (((N1.keep sk2.1 rfl).keep f3 rfl).append W3) (ntt_keep (ntt_keep ntt1 sk2.1 sk2.2 m1 m2 rfl (by decide)) f3 o3 m1 m2 (by decide +kernel) (by decide)) hys hperm hsrt r133 hpc3 hr3

end

#guard_axioms queries_many
#guard_axioms to_sorted

end

end ProverAsm.Whir.Rec.Sparse
