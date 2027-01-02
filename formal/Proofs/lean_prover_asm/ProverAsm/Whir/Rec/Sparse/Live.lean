module

public import ProverAsm.Whir.Rec.Sparse.Filled
public import ProverAsm.Whir.Rec.Sparse.Walks3
import all ProverAsm.Whir.Rec.Sparse.Walks3
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The sparse arm: the buffers of the live blocks' marks (x86-64)

`to_live`: from directive 5105 to 5491. RBX holds the eight bytes of the first end of the plan, which is `0`; `96(%rsp)` has a zeroed byte for each of the `2 ^ (μ - 10)` rows. `Cx.malloc`: a call of `malloc`.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (eq_nat)
open ProverAsm.Whir.Rec.OpenFirst (part_ok extra_of)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 5105 to 5491. -/
def limM : List (Nat × Nat × Nat) := [(0, 0, 8)]
def limN : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 48, 56)]
def limO : List (Nat × Nat × Nat) := [(0, 104, 112)]

end

public section

theorem site_end : (5106, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem site_rows : (5119, some rustAllocZeroedLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **A call of `malloc`** through its GOT slot at directive `i`, for `n` bytes. -/
theorem Cx.malloc (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hz : MallocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) {i : Nat} (hi : (i, some "malloc@GOTPCREL") ∈ callsIn recCode 0 recCode.length)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hr : Reaches s0 st) {n : Nat} (hn : 0 < n) (hdi : (reg st.data .rdi).toNat = n)
    (refused : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 →
      StepKept m0 own st.data st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((reg st'.data .rax, n) :: own) L st'.data → StepKept m0 own st.data st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax ≠ 0 →
      MallocAligned n (reg st'.data .rax) → (reg st'.data .rax, n) ∉ own → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have H := C.home
  refine lib_step (hz σ') hpc ⟨hk.rtPre H (by omega) hSr, by rw [hdi]; exact hn, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H C.args hk (by decide) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp2)
  have sk : StepKept m0 own st.data st2.data := ⟨hf2, hs2.sub fun b hb ↦ List.mem_cons_of_mem _ hb⟩
  have hf := hM.frame.trans hf2
  rw [List.append_nil] at hf
  have hs := hM.same.trans (hs2.sub fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb))
  have hps : ∀ q, InRange ps proverStateBytes q → st2.data.dmem.get? q = d1.get? q := fun q hq ↦ (hs2 _ List.mem_cons_self q hq).trans (hM.state q hq)
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, hal8, hno, hk2⟩
  · exact refused st2 σ2 ⟨⟨hk2, hf, hs, hM.sub⟩, hps⟩ (hpc2.trans hret) h0 sk hsv2 hr2 fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 h0 h1 h2
  · exact cont st2 σ2 ⟨⟨hk2, hf, hs, fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, hps⟩ sk (hpc2.trans hret) h0 hal8 hno hsv2 hr2

/-- **The live blocks' marks are there**, for `N` rows. -/
theorem to_live {N : Nat} (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hmal : MallocSpec rt Sr) (hz : RustAllocZeroedSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data)
    (h1 : ∀ b ∈ own1, b ∈ own) (h0 : 0 < N) (hN : N < 2 ^ 62) (w456 : FrWord m0 456 N st.data) (hpc : st.pc = Host.addrOf (k + 5105)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' e q, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((q, N) :: (e, 8) :: own) (L ++ frOf limM ++ frOf limN ++ frOf limO) st'.data → FrSame m0 recFrame frN (frOf limM ++ frOf limN ++ frOf limO) st.data.dmem st'.data.dmem →
      OwnSame own st.data.dmem st'.data.dmem → (e, 8) ∉ own → (q, N) ∉ (e, 8) :: own → Ws m0 [(40, N), (96, q.toNat)] st'.data → WordAt st'.data.dmem e 8 0 → BytesAt st'.data.dmem q (List.replicate N 0) → reg st'.data .rbx = e → reg st'.data .r12 = reg st.data .r12 →
      st'.pc = Host.addrOf (k + 5491) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨hE, hgw⟩ := got_region C.home hM.kept (l := "malloc") (by decide)
  refine C.go hM hpc hr tA (A := bA) (g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "malloc"]) (es := [(gotAddr "malloc", 8)]) rfl hE ⟨.inl rfl, trivial⟩ ⟨⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩, trivial⟩ ⟨rfl, trivial⟩
    ⟨fun s1 hh1 hr1 ↦ ?_, trivial⟩ (labels := ⟨⟨0, _, rfl, rfl, rfl⟩, trivial⟩)
  obtain ⟨hM1, f1, o1, -, rg1, -⟩ := C.end0 hM hh1 hE rfl (recFrame + 8) 0 rfl (by omega) limM (by decide +kernel) (by decide)
  refine C.malloc hmal hSr site_end hM1 hh1.2.2.1 hh1.2.2.2 hr1 (n := 8) (by decide) (congrArg BitVec.toNat (rg1 .rdi rfl)) (fun s2 σ2 hM2 hpc2 h00 sk2 _ hr2 hstop ↦ ?_) fun s2 σ2 hM2 sk2 hpc2 h00 hal hno hsv2 hr2 ↦ ?_
  -- `malloc` refused.
  · refine C.go hM2 hpc2 (.refl s2) tB0 (A := bB0) (g := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr h00), trivial⟩ trivial ⟨trivial, trivial⟩ ⟨fun s3 h3 hr3 ↦ ?_, trivial⟩
    obtain ⟨hM3, -, -, -, -, -⟩ := C.end0 hM2 h3 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
    exact C.go hM3 h3.2.2 hr3 tH (A := bH) (g := gv s3.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) (es := []) rfl noExtra ⟨.inl rfl, trivial⟩ trivial ⟨rfl, trivial⟩
      ⟨fun s4 h4 hr4 ↦ .done _ (stop _ (hstop s4 hr4 (.inr h4.2.2.1))), trivial⟩
  have w2 : FrWord m0 456 (BitVec.ofNat 64 N).toNat s2.data := by rw [nat64 (by omega)]; exact (f1.frWord w456 (by decide) (by decide) |> fun h ↦ sk2.1.frWord h rfl (by decide))
  have he : (reg s2.data .rax, 8) ∈ (reg s2.data .rax, 8) :: own := List.mem_cons_self
  have hE2 : Extra S m0 s2.data [(reg s2.data .rax, 8)] := extra_of C.home hM2.kept (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos 7, _, he, 0, (BitVec.add_zero _).symm, Nat.le_refl _⟩) (List.pairwise_singleton _ _)
  have hnn : ∀ {m : MachineData} {d : Nat → BitVec 64}, (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s2.data .rax + BitVec.ofInt 64 0) (reg s2.data .rax + BitVec.ofInt 64 0)) (BitVec.ofNat 64 0)) = true → False := fun h ↦ by
    rw [and_same, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h00 ((is_eq h).mpr rfl)
  have nz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N)) (BitVec.ofNat 64 0) = false := by rw [and_same, eq_nat (by omega) (by decide)]; exact decide_eq_false (by omega)
  have rax2 : reg s2.data .rax = reg s2.data .rax + BitVec.ofInt 64 0 := (BitVec.add_zero _).symm
  let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s2.data .rax, BitVec.ofNat 64 N]
  refine C.go hM2 hpc2 hr2 tB (A := bB) (g := g2) (es := [(reg s2.data .rax, 8)]) rfl hE2 ⟨.inl rfl, .inr (.inr rax2), trivial⟩ ⟨⟨rfl, .inl ⟨rfl, by decide, w2⟩⟩, trivial⟩ ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s3 h3 _ ↦ (hnn (m := s2.data) (d := g2) h3.2.1.1).elim, fun s3 h3 _ ↦ ?_, fun s3 h3 _ ↦ absurd (nz.symm.trans h3.2.1.1) (by decide), fun s3 h3 hr3 ↦ ?_, trivial⟩
  · exfalso
    have h : (low .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 N))).msb = true := h3.2.1.1
    rw [and_same, low_W64] at h
    have : 2 * (BitVec.ofNat 64 N).toNat ≥ 2 ^ 64 := BitVec.msb_eq_true_iff_two_mul_ge.mp h
    rw [nat64 (by omega)] at this
    omega
  obtain ⟨hM3, f3, o3, fw3, rg3, -, -⟩ := C.endW (own2 := own) hM2 h3 hE2 rfl h1 (fun b hb ↦ List.mem_cons_of_mem _ hb) (recFrame + 8) 0 rfl (by omega) [(0, 0, 8), (0, 48, 56), (1, 0, 8)] (by decide +kernel) fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .inl (by decide)
    · exact .inl (by decide)
    · exact .inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, he, hno, fun _ h ↦ h⟩
  have w3 : FrWord m0 40 N s3.data := by
    have := fw3 (o := 40) (v := .var 19) (by decide +kernel)
    have e : (Sym.eval (bB.envAt k g2 s2.data) (.var 19)).toNat = N := nat64 (by omega)
    rwa [e] at this
  have he0 : WordAt s3.data.dmem (reg s2.data .rax) 8 0 := by
    have := leaf_word h3.1 (r := 1) (o := 0) (v := .lit 0) (by decide +kernel) (b := reg s2.data .rax) (n := 8) rfl
    rwa [show reg s2.data .rax + BitVec.ofNat 64 0 = reg s2.data .rax from BitVec.add_zero _] at this
  have rbx3 : reg s3.data .rbx = reg s2.data .rax := (rg3 .rbx rfl).trans (BitVec.add_zero _)
  have f13 := (f1.trans sk2.1).trans f3
  rw [List.append_nil] at f13
  have o13 : OwnSame own st.data.dmem s3.data.dmem := (o1.trans sk2.2).trans o3
  refine C.zeroed hz hSr site_rows hM3 h3.2.2.1 h3.2.2.2 hr3 (n := N) h0 ((congrArg BitVec.toNat (rg3 .rdi rfl)).trans (nat64 (by omega))) (rg3 .rsi rfl) (fun s4 σ4 hM4 hpc4 h04 sk4 hsv4 hr4 hstop ↦ ?_) fun s4 σ4 hM4 sk4 hpc4 h04 hzs hno4 hsv4 hr4 ↦ ?_
  -- `__rust_alloc_zeroed` refused.
  · refine C.go hM4 hpc4 (.refl s4) tC (A := bC) (g := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s4.data .rax]) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), trivial⟩ trivial ⟨trivial, trivial, trivial⟩
      ⟨fun s5 h5 _ ↦ absurd ((not_eq h5.2.1.1).mp ((and_same _).trans h04)) (by decide), fun s5 h5 hr5 ↦ ?_, trivial⟩
    obtain ⟨hM5, f5, -, -, rg5, -⟩ := C.end0 hM4 h5 noExtra rfl recFrame 8 rfl (by omega) limO (by decide +kernel) (by decide)
    have w5 : FrWord m0 40 (BitVec.ofNat 64 N).toNat s5.data := by rw [nat64 (by omega)]; exact f5.frWord (sk4.1.frWord w3 rfl (by decide)) (by decide) (by decide)
    refine C.go hM5 h5.2.2 hr5 tR (A := bR) (g := gv s5.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 N]) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr ((rg5 .r14 rfl).trans ((hsv4 .r14 rfl).trans (rg3 .r14 rfl)))), trivial⟩
      ⟨⟨rfl, .inl ⟨rfl, by decide, w5⟩⟩, trivial⟩ ⟨rfl, trivial⟩ ⟨fun s6 h6 hr6 ↦ .done _ (stop _ (hstop s6 hr6 (.inl ⟨h6.2.2.1, ?_⟩))), trivial⟩
    rw [show reg s6.data .rdi = _ from h6.1.regs .rdi _ rfl]
    show BitVec.ofNat 64 1 ≠ 0
    decide
  refine C.go hM4 hpc4 hr4 tC (A := bC) (g := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s4.data .rax]) (es := []) rfl noExtra ⟨.inl rfl, .inr (.inr rfl), trivial⟩ trivial ⟨trivial, trivial, trivial⟩
    ⟨fun s5 h5 hr5 ↦ ?_, fun s5 h5 _ ↦ absurd ((and_same _).symm.trans ((not_eq h5.2.1.1).mpr rfl)) h04, trivial⟩
  obtain ⟨hM5, f5, o5, fw5, rg5, -⟩ := C.end0 hM4 h5 noExtra rfl recFrame 8 rfl (by omega) limO (by decide +kernel) (by decide)
  have f15 := (f13.trans sk4.1).trans f5
  rw [List.append_nil] at f15
  have i2 : ∀ b ∈ (reg s2.data .rax, 8) :: own, b ∈ (reg s4.data .rax, N) :: (reg s2.data .rax, 8) :: own := fun b hb ↦ List.mem_cons_of_mem _ hb
  have keep1 : ∀ i < 8, s5.data.dmem.get? (reg s2.data .rax + BitVec.ofNat 64 i) = s3.data.dmem.get? (reg s2.data .rax + BitVec.ofNat 64 i) := fun i hi ↦
    (Eqs.ofOwn o5 (.inr ⟨_, i2 _ he, rfl, Nat.le_refl _⟩) i hi).trans (Eqs.ofOwn sk4.2 (.inr ⟨_, he, rfl, Nat.le_refl _⟩) i hi)
  refine cont s5 σ4 _ _ hM5 f15 ((o13.trans (sk4.2.sub fun b hb ↦ List.mem_cons_of_mem _ hb)).trans (o5.sub fun b hb ↦ i2 b (List.mem_cons_of_mem _ hb))) hno hno4 (.cons (f5.frWord (sk4.1.frWord w3 rfl (by decide)) (by decide) (by decide)) (.cons (fw5 (o := 96) (v := .var 18) (by decide +kernel)) .nil))
    (he0.of_agree keep1) (fun i hi ↦ ?_) ((rg5 .rbx rfl).trans ((hsv4 .rbx rfl).trans rbx3)) ((rg5 .r12 rfl).trans ((hsv4 .r12 rfl).trans ((rg3 .r12 rfl).trans ((hsv2 .r12 rfl).trans (rg1 .r12 rfl))))) h5.2.2 hr5
  rw [List.length_replicate] at hi
  exact (Eqs.ofOwn o5 (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩) i hi).trans (hzs i (by rw [List.length_replicate]; exact hi))

end

#guard_axioms Cx.malloc
#guard_axioms to_live

end

end ProverAsm.Whir.Rec.Sparse
