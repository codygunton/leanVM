module

public import ProverAsm.Whir.Rec.Sparse.Kit
public import ProverAsm.Whir.Rec.Sparse.Walks1
import all ProverAsm.Whir.Rec.Sparse.Walks1
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm: the twiddles and the nonzeros' buffer (x86-64)

`nums`: the sizes of the sparse transform, in words of the frame. `to_pairs`: from directive 4652 each run comes to the loop that writes the nonzeros (4832), with the twiddles' tables at `1168(%rsp)`, or ends at a refused
allocation of `standard` or of the nonzeros' buffer. The panics on the way have no run.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Commit.X64.Keep (sub_nat ult_nat eq_nat)
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option maxRecDepth 2000

@[expose] public section

/-- **The sizes of the sparse transform** in the frame: `2 ^ μ` outputs, `2 ^ R` replicas, windows of `2 ^ 10` positions, strips of `16`. The `tracing` span at 960 is of no subscriber. -/
def nums (μ R : Nat) : List (Nat × Nat) :=
  [(936, μ + R), (944, 10), (960, 2), (992, 0), (2088, 2 ^ μ), (848, 2 ^ μ), (2096, 1024), (600, 16), (840, μ - 10), (360, μ - 10), (552, 2 ^ R), (2456, 2 ^ R), (456, 2 ^ (μ - 10))]

def limB : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 368, 376), (0, 464, 472), (0, 560, 568), (0, 608, 616), (0, 848, 864), (0, 944, 960), (0, 968, 976), (0, 1000, 1008), (0, 1888, 1896), (0, 2096, 2112), (0, 2464, 2472)]

/-- The ranges of the frame that the code writes from 4652 to 4832. -/
def wroteA : List (Nat × Nat) := frOf [(0, 0, 8)] ++ [(1168, 1168 + 48)] ++ frOf limB ++ []

end

public section

theorem site_nz : (4690, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

theorem shr_top {m : Nat} (h : m ≤ 63) : BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ 63)) (BitVec.ofNat 64 (63 - m)) = BitVec.ofNat 64 (2 ^ m) :=
  (by decide +kernel : ∀ m ≤ 63, BinOp.apply .shr .W64 (BitVec.ofNat 64 (2 ^ 63)) (BitVec.ofNat 64 (63 - m)) = BitVec.ofNat 64 (2 ^ m)) m h

theorem and_even {n : Nat} (hn : n < 2 ^ 58) : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711742) = BitVec.ofNat 64 (2 * (n / 2)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by omega), nat64 (by omega), nat64 (by omega)]
  have d : (n &&& 288230376151711742) / 2 = n / 2 := by
    rw [show 2 = 2 ^ 1 from rfl, Nat.and_div_two_pow, show 288230376151711742 / 2 ^ 1 = 2 ^ 57 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have m : (n &&& 288230376151711742) % 2 = 0 := by
    rw [show 2 = 2 ^ 1 from rfl, Nat.and_mod_two_pow, show 288230376151711742 % 2 ^ 1 = 0 from rfl, Nat.and_zero]
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {R : MachineState → Prop} {μ ρ n : Nat} {qp vp : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **To the loop that writes the nonzeros.** `qp`, `vp`: the queries' buffer and their weights'. -/
theorem to_pairs (C : Cx k rt S σ T pool wp tb cell sc taken a.ps m0) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim)) (halloc : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines own st.data) (hμ : 12 ≤ μ) (hρ : μ + ρ ≤ 27) (hn : 2 ≤ n) (hn' : n < 2 ^ 20)
    (ws : Ws m0 [(720, 63 - μ), (168, n), (200, qp.toNat), (40, vp.toNat)] st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (μ + ρ)) (r15 : reg st.data .r15 = BitVec.ofNat 64 ρ)
    (r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)) (r13 : reg st.data .r13 = 1) (r14 : reg st.data .r14 = BitVec.ofNat 64 n) (hpc : st.pc = Host.addrOf (k + 4652)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' ev tb' p, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ'' lines ((p, 32 * n) :: (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own) wroteA st'.data →
      Ws m0 (nums μ ρ) st'.data → NttAt st'.data.dmem (fr m0 1168) ev tb' (μ + ρ) → (p, 32 * n) ∉ (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own → p.toNat % 8 = 0 →
      reg st'.data .rax = p → reg st'.data .rcx = 0 → reg st'.data .rdx = BitVec.ofNat 64 (2 * (n / 2)) → reg st'.data .rsi = off p 40 → reg st'.data .rdi = vp → reg st'.data .r9 = qp → reg st'.data .r15 = BitVec.ofNat 64 n →
      st'.pc = Host.addrOf (k + 4832) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have b := rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  -- The call of `standard`.
  refine C.go (Mid.start hk) hpc hr vA (A := aA) (g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) rfl noExtra ⟨.inl rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨fun s1 h1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -, -, -, rg1, rp1⟩ := C.end0 (Mid.start hk) h1 noExtra rfl (recFrame + 8) 0 rfl (by omega) [(0, 0, 8)] (by decide +kernel) (by decide)
  have e1 : reg s1.data .rsi = BitVec.ofNat 64 (μ + ρ) := (rg1 .rsi rfl).trans rbx
  refine standard_at (o := 1168) (by decide) hE C.home C.args (ro_of hE hI) hstd hSr hM1 h1.2.2.1 hr1 (rp1 .rdi rfl) (N := μ + ρ) (by rw [e1]; exact nat64 (by omega)) (by omega) (by omega) stop
    fun s2 σ2 ev tb' hM2 hpc2 hsv2 hntt hr2 ↦ ?_
  have sv : ∀ {r : Reg64} {v : BitVec 64}, calleeSaved r = true → vA.S0.reg r = some (.reg r) → reg st.data r = v → reg s2.data r = v := fun h h' e ↦ ((hsv2 _ h).trans (rg1 _ h')).trans e
  have ws2 := ws.keep hM2.frame rfl
  -- The sizes.
  let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 (μ + ρ), BitVec.ofNat 64 (2 ^ 63), BitVec.ofNat 64 n, BitVec.ofNat 64 ρ, BitVec.ofNat 64 (63 - μ)]
  have z : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
    rw [and_same, eq_nat (by omega) (by decide)] at h
    rw [← h]
    exact decide_eq_false (by omega)
  refine C.go hM2 (hpc2.trans h1.2.2.2) hr2 vB (A := aB) (g := g2) rfl noExtra
    ⟨.inl rfl, .inr (.inr (sv rfl rfl rbx)), .inr (.inr (sv rfl rfl r12)), .inr (.inr (sv rfl rfl r13)), .inr (.inr (sv rfl rfl r14)), .inr (.inr (sv rfl rfl r15)), trivial⟩
    ⟨⟨rfl, .inl ⟨rfl, by decide, word_nat (ws2.get (by simp))⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, word_nat (ws2.get (by simp))⟩⟩, trivial⟩ ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun _ h _ ↦ ?_, fun _ h _ ↦ absurd (z _ h.2.1.1) (by decide), fun s3 h3 hr3 ↦ ?_, trivial⟩
  · exfalso
    have h1 : ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711743)) && (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711743))) = true := h.2.1.1
    rw [ult_nat (by omega) (by decide), decide_eq_true (by omega : n < 288230376151711743)] at h1
    exact absurd h1 (by simp)
  obtain ⟨hM3, f3, hs3, fw3, rg3, -⟩ := C.end0 hM2 h3 noExtra rfl (recFrame + 8) 0 rfl (by omega) limB (by decide +kernel) (by decide)
  have pw : ∀ {j}, j ≤ 27 → (2 : Nat) ^ j < 2 ^ 64 := fun h ↦ Nat.pow_lt_pow_right (by decide) (by omega)
  have e53 : BinOp.apply .sub .W64 (BitVec.ofNat 64 53) (BitVec.ofNat 64 (63 - μ)) = BitVec.ofNat 64 (μ - 10) := by rw [sub_nat (by omega) (by decide)]; congr 1; omega
  have ek : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .sub .W64 (BitVec.ofNat 64 53) (BitVec.ofNat 64 (63 - μ))) = BitVec.ofNat 64 (2 ^ (μ - 10)) := by rw [e53, shl_nat 1 (by omega), Nat.one_mul]
  have eR : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 ρ) = BitVec.ofNat 64 (2 ^ ρ) := by rw [shl_nat 1 (by omega), Nat.one_mul]
  have eμ := shr_top (m := μ) (by omega)
  have e32 : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by rw [shl_nat n (by decide), Nat.mul_comm]; rfl
  have fw : ∀ {o x : Nat} {v : Sym}, hasWord aB vB.S2 0 (o + 8) v = true → v.eval (aB.envAt k g2 s2.data) = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x s3.data := fun h e hx ↦ by
    have := fw3 h
    rwa [e, nat64 hx] at this
  have N3 : Ws m0 (nums μ ρ) s3.data :=
    .cons (fw (v := .var 18) (by decide +kernel) rfl (by omega)) <| .cons (fw (v := .lit 10) (by decide +kernel) rfl (by decide)) <| .cons (fw (v := .lit 2) (by decide +kernel) rfl (by decide)) <|
    .cons (fw (v := .lit 0) (by decide +kernel) rfl (by decide)) <| .cons (fw (v := .bin .shr .W64 (.var 19) (.var 22)) (by decide +kernel) eμ (pw (by omega))) <|
    .cons (fw (v := .bin .shr .W64 (.var 19) (.var 22)) (by decide +kernel) eμ (pw (by omega))) <| .cons (fw (v := .lit 1024) (by decide +kernel) rfl (by decide)) <| .cons (fw (v := .lit 16) (by decide +kernel) rfl (by decide)) <|
    .cons (fw (v := .bin .sub .W64 (.lit 53) (.var 22)) (by decide +kernel) e53 (by omega)) <| .cons (fw (v := .bin .sub .W64 (.lit 53) (.var 22)) (by decide +kernel) e53 (by omega)) <|
    .cons (fw (v := .bin .shl .W64 (.lit 1) (.var 21)) (by decide +kernel) eR (pw (by omega))) <| .cons (fw (v := .bin .shl .W64 (.lit 1) (.var 21)) (by decide +kernel) eR (pw (by omega))) <|
    .cons (fw (v := .bin .shl .W64 (.lit 1) (.bin .sub .W64 (.lit 53) (.var 22))) (by decide +kernel) ek (pw (by omega))) .nil
  have ws3 := ws2.keep f3 (by rfl)
  refine C.alloc halloc hSr site_nz hM3 h3.2.2.1 h3.2.2.2 hr3 (n := 32 * n) (by omega) (by rw [(rg3 .rdi rfl).trans e32]; exact nat64 (by omega)) (rg3 .rsi rfl)
    (fun s4 σ4 hM4 hpc4 h0 sk4 hsv4 hr4 hstop ↦ ?_) fun s4 σ4 hM4 sk4 hpc4 h0 hal8 hno hsv4 hr4 ↦ ?_
  all_goals
    have ws4 := ws3.keep sk4.1 rfl
    let g4 := gv s4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg s4.data .rax, BitVec.ofNat 64 n, vp, qp]
    refine C.go hM4 hpc4 (.refl s4) vC (A := aC) (g := g4) rfl noExtra
      ⟨.inl rfl, .inr (.inr rfl), .inr (.inr ((hsv4 .r14 rfl).trans (rg3 .r14 rfl))), .inr (.inr ((hsv4 .r15 rfl).trans (rg3 .r15 rfl))), trivial⟩
      ⟨⟨rfl, .inl ⟨rfl, by decide, ws4.get (o := 40) (v := vp.toNat) (by simp)⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, ws4.get (o := 200) (v := qp.toNat) (by simp)⟩⟩, trivial⟩ ⟨trivial, trivial, trivial, trivial⟩ ⟨fun s5 h5 hr5 ↦ ?_, fun s5 h5 hr5 ↦ ?_, fun s5 h5 hr5 ↦ ?_, trivial⟩
  · obtain ⟨hM5, -, -, -, rg5, -⟩ := C.end0 hM4 h5 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
    exact C.refused hM5 h5.2.2 hr5 (A := aR 7790 7795 8) (al := 8) (by decide) vRN (g := gv s5.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []) rfl ⟨.inl rfl, .inr (.inr (rg5 .r14 rfl)), trivial⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
      fun st' h1 h2 ↦ stop _ (hstop st' h1 h2)
  · exact absurd ((is_eq h5.2.1.2.1).mp ((and_same _).trans h0)) (by decide)
  · exact absurd ((is_eq h5.2.1.2.1).mp ((and_same _).trans h0)) (by decide)
  · exact absurd ((and_same _).symm.trans ((is_eq h5.2.1.1).mpr rfl)) h0
  · obtain ⟨hM5, f5, hs5, -, rg5, -⟩ := C.end0 hM4 h5 noExtra rfl recFrame 8 rfl (by omega) [] (by decide +kernel) rfl
    have m1 : (ev, 8 * (nttEvals (μ + ρ)).length) ∈ (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := List.mem_cons_self
    have m2 : (tb', tableBytes * (μ + ρ)) ∈ (ev, 8 * (nttEvals (μ + ρ)).length) :: (tb', tableBytes * (μ + ρ)) :: own := List.mem_cons_of_mem _ List.mem_cons_self
    have n3 := ntt_keep hntt f3 hs3 m1 m2 (by decide +kernel) (by decide)
    have n4 := ntt_keep n3 sk4.1 sk4.2 m1 m2 rfl (by decide)
    have n5 := ntt_keep n4 f5 hs5 (List.mem_cons_of_mem _ m1) (List.mem_cons_of_mem _ m2) rfl (by decide)
    exact cont s5 σ4 ev tb' _ hM5 ((N3.keep sk4.1 rfl).keep f5 rfl) n5 hno hal8 (rg5 .rax rfl) (rg5 .rcx rfl) ((rg5 .rdx rfl).trans (and_even (by omega))) (rg5 .rsi rfl) (rg5 .rdi rfl) (rg5 .r9 rfl) (rg5 .r15 rfl) h5.2.2 (hr4.trans hr5)
  · exfalso
    have := ofNat_inj64 (by omega) (by decide) ((not_eq h5.2.1.1).mpr rfl : BitVec.ofNat 64 n = BitVec.ofNat 64 1)
    omega

end

end

end ProverAsm.Whir.Rec.Sparse
