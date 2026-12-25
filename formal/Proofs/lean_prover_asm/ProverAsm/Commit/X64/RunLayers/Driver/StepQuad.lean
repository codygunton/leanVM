module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallQuad
public import ProverAsm.Commit.X64.RunLayers.Quad.Kit
public import ProverAsm.Commit.X64.RunLayers.Driver.StepBlk
public import ProverAsm.Commit.X64.RunLayers.Driver.SweepQuad

/-!
# `run_layers`' driver: the radix-4 sweep over every block

`c261_step`: at `c261` (`AllP 2`, block `j` in ghost `26`) the code calls the radix-4 closure on block `j`
(`blk_call`); its contract (`QuadIn`, a hypothesis) sweeps the block (`QuadPost.toSweep`). `c265_step`: after the
call, on to the next block, the next head or the return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (QuadArgs QuadPre QuadPost)
open ProverAsm.Commit.X64.RunLayers.Quad (QuadIn)
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The radix-4 closure's label. -/
abbrev s1Label : Label :=
  "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss1_0B8_"

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- What the closure accesses at a call is within `Rd` and `Wr`. -/
theorem quad_foot {tr : StepRel} [hU : DriverRun tr S a m0] (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S)
    {d : MachineData}
    (hd : rspOf d = fb m0) (hb : Base S a m0 d) {L b : Nat} {src : BitVec 64} (hL : a.outer ≤ L) (hLN : L + 2 ≤ a.N)
    (hbl : b < 2 ^ (L - a.outer)) (hsrc : src = 0 ∨ ∃ xs, a.src = some (src, xs)) :
    Foot Sc (quadA a m0 L b src).blk (8 * (quadA a m0 L b src).be) (quadA a m0 L b src).self a.dim
      (Quad.offs (quadA a m0 L b src))
        ((quadA a m0 L b src).src.map fun p => (quadA a m0 L b src).shape.srcBlk p.1) d hU.Rd hU.Wr := by
  have hst : (quadA a m0 L b src).start = b * (a.numNtts * 2 ^ (a.N - L)) := congrArg (b * ·) (quadA_be hLN b src)
  rw [quadA_blk hLN, quadA_be hLN]
  refine foot_call h hSc hd hb hL (by omega) hbl hsrc (fun x hx => ?_) fun p hp => ?_
  · simp only [Quad.offs, quadA, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.inl ⟨56, by decide, by dsimp only; omega, rfl⟩, .inr (.inl rfl),
      .inr (.inr (.inl ⟨(".LCPI636_0", layersShuffleBytes), by simp [runLayersTables], rfl⟩)),
      .inl ⟨16, by decide, by dsimp only; omega, rfl⟩, .inl ⟨144, by decide, by dsimp only; omega, rfl⟩,
      .inl ⟨48, by decide, by dsimp only; omega, rfl⟩,
      .inl ⟨128, by decide, by dsimp only; omega, rfl⟩, .inl ⟨24, by decide, by dsimp only; omega, rfl⟩,
      .inl ⟨232, by decide, by dsimp only; omega, rfl⟩,
      .inl ⟨256, by decide, by dsimp only; omega, rfl⟩, .inl ⟨168, by decide, by dsimp only; omega, rfl⟩]
  · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    change srcOf a src = some q at hq
    unfold srcOf at hq
    split_ifs at hq with hz
    cases hq
    exact ⟨hz, by rw [← hst]; rfl⟩

/-- **The radix-4 closure** in a sweep from `g 20` of radix `2^2`. -/
theorem quad_clo {tr : StepRel} [hU : DriverRun tr S a m0] (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S)
    (hquad : QuadIn tr hU.Rd hU.Wr s1Label Sc)
    {done : (Nat → BitVec 64) → Nat → Bool}
    {g : Nat → BitVec 64} {d : MachineData} (hSw : SwP 2 done S a m0 g d) : CloOk tr S Sc a m0 2 capsQ s1Label g := by
  obtain ⟨-, -, hfL, hLN, hrad, h21c, -⟩ := hSw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  have h3 : 2 ≤ a.N - (g 20).toNat := hrad ▸ radixLayers_le _
  have src_or : g 21 = 0 ∨ ∃ xs, a.src = some (g 21, xs) := h21c.imp id fun h => h.2
  have hR8 : 4 * 2 ^ (a.N - (g 20).toNat - 2) = 2 ^ (a.N - (g 20).toNat) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  refine ⟨fun (b : Nat) (d : MachineData) => QuadPre Sc (quadA a m0 (g 20).toNat b (g 21)) d ∧ Foot Sc
    (quadA a m0 (g 20).toNat b (g 21)).blk
      (8 * (quadA a m0 (g 20).toNat b (g 21)).be) (quadA a m0 (g 20).toNat b (g 21)).self a.dim
      (Quad.offs (quadA a m0 (g 20).toNat b (g 21)))
        ((quadA a m0 (g 20).toNat b (g 21)).src.map fun p : BitVec 64 × Nat =>
          (quadA a m0 (g 20).toNat b (g 21)).shape.srcBlk p.1) d hU.Rd hU.Wr,
    fun b => QuadPost Sc (quadA a m0 (g 20).toNat b (g 21)),
    fun b _ hP => hquad _ _ hP.1 hP.2, fun b hb d hd hb' hk hF hC hrdi hrsi =>
      ⟨quad_pre h hSc hd hb' hk (le_trans ho hfL) (by omega) hb src_or hF hC hrdi hrsi,
        quad_foot h hSc hd hb' (le_trans ho hfL) (by omega) hb src_or⟩,
    fun b d d' hPc hq => ⟨?_, hq.2.2.1, hq.2.2.2, fun r l hrj hl => ?_⟩⟩
  · have hso := hq.2.1
    rwa [quadA_blk (by omega), quadA_be (by omega)] at hso
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hgb, -⟩ := hPc.1
    refine (QuadPost.toSweep hq (logD := a.N) (outer := a.outer) (pre_dim h).2 (pre_dim h).1
      (le_trans ho hfL) hrad rfl rfl hgb
      (p := r) (l := l) (by show r / (4 * 2 ^ (a.N - (g 20).toNat - 2)) = _; rw [hR8]; exact hrj) hl).trans ?_
    show sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub (g 20).toNat
      (bufAt d.dmem (((srcOf a (g 21)).map (·.1)).getD a.bufPtr) a.numNtts) r l = _
    rw [srcOf_inP]

/-- **From `c261`**: the radix-4 closure on block `g 26`, to `c265`. -/
theorem c261_step {tr : StepRel} [hU : DriverRun tr S a m0] (hp : Placed code k) (h : RunLayersPre S a m0)
    (hSc : Sc + 224 ≤ S) (hquad : QuadIn tr hU.Rd hU.Wr s1Label Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c261 (AllP 2 S a m0) g st) :
    Eventually tr
      (fun s ↦ (∃ g', At2 k m0 224 (Out S a m0) NoH c265 (RetP 2 S a m0) g' s ∧ μRet a g' < μAll a g) ∨ AtStop s)
      st := by
  refine At2.walkR hU.lift hp hA (in8 h (by omega) rfl rfl hA hA.p.1.2.1)
    (cuts := cuts) (jt := jt) w261 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨rsp, rdi, rsi⟩ := r261
  exact blk_call h hSc rfl rfl rfl rfl (caps := capsQ) (by decide)
    (quad_clo h hSc hquad hA.p.1) hA hm hpc e261 c261c rsp rdi rsi k261

/-- **From `c265`**: the next block, the next head or the return. -/
theorem c265_step {tr : StepRel} [hU : DriverRun tr S a m0] (hp : Placed code k) (h : RunLayersPre S a m0)
    (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c265 (RetP 2 S a m0) g st) :
    Eventually tr (AfterRet k S a m0 c261 2 g) st := by
  obtain ⟨v9, v20, v26, v22, hnb, hLN, hN⟩ := end_vals h hA
  have hall : ∀ {b}, (SBool.not (SBool.cmp .eq .W64 (.var 22) (.var 26))).eval (c265.envAt k g st.data) = b →
      b = false → (g 26).toNat = 2 ^ ((g 20).toNat - a.outer) := fun hc hb => by
    have := cond_ne v22 v26 hnb (g 26).isLt hc
    rw [hb] at this
    exact (of_decide_eq_true this).symm
  refine At2.walkR hU.lift hp hA (in8 h hS rfl rfl hA hA.p.1.2.1)
    (cuts := cuts) (jt := jt) w265 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (end_blk rfl rfl rfl hA hm hpc e265a v265a fun he => by
      have := cond_ne v22 v26 hnb (g 26).isLt hc.1; simp [he] at this),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (end_retR h hS rfl hA hm hpc x265 (hall hc.2.1 rfl)
      (of_decide_eq_true (cond_next v20 v9 (r := 2) (by omega) (by omega) hc.1))),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (end_head h hS rfl hA hm hpc e265b v265b (hall hc.2.1 rfl)
      (by have := of_decide_eq_false (cond_next v20 v9 (r := 2) (by omega) (by omega) hc.1); omega)
      (by decide)), trivial⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
