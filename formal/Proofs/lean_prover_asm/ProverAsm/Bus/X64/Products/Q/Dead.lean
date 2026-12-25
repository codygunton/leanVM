module

public import ProverAsm.Bus.X64.Products.Q.Kit

/-!
# `gkr::prove_products_with`: `Q`'s panics that the pool refutes

A leaf of `Q` at one of these panics is not taken (decision 14(c): an internal panic is refuted, not
a stop). Its conditions read the `Pool` (region 26, at ghost 229 `pool`) or `TOPOLOGY` (constant
region 21), and every phase of `Q`'s pool (`QPl`) keeps these words as at a ready pool
(`QPl.words`): the phases write the `Pool` only at `PhOff`'s offsets, none of these.

- `poisonQ 540`, `poisonQ 548` (or `poisonP` false): a lock's poison byte not `0`, the branch to
  `unwrap_failed` (8981, 8994 after the dispatch lock, 9020, 9030 after the panic lock);
- `zeroTQ`: no worker (the count at 584 `0`), the branch to `slice_index_fail` (9005, 9013);
- `topoZ`: the threads' count times 16 `0`, the branch to `panic_const_div_by_zero` (9171).

`q_leafPoolDead`: a leaf under one of them (`deadP`) is not taken.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- A lock's poison byte at offset `o` of the `Pool` (region 26) `0`. -/
def poisonP (o : Nat) : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 26 o 1)) (.un (.zext .W8) .W32 (.load 26 o 1))) (.lit 0)

/-- A lock's poison byte at offset `o` of the `Pool` (region 26) not `0`. -/
def poisonQ (o : Nat) : SBool := .not (poisonP o)

/-- No worker: the workers' count (offset 584 of the `Pool`, region 26) `0`. -/
def zeroTQ : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 26 584 8) (.load 26 584 8)) (.lit 0)

/-- `TOPOLOGY`'s threads (its two counts, constant region 21) times 16 `0`. -/
def topoZ : SBool :=
  .cmp .eq .W64 (.bin .shl .W64 (.bin .add .W64 (.load 21 8 8) (.load 21 0 8)) (.lit 4)) (.lit 0)

/-- **A condition no leaf of `Q` meets** on the pool: a poisoned lock (either form), no worker, no
thread. -/
def deadP (cs : List (SBool × Bool)) : Bool :=
  cs.contains (poisonQ 540, true) || cs.contains (poisonQ 548, true) || cs.contains (poisonP 540, false) ||
    cs.contains (poisonP 548, false) || cs.contains (zeroTQ, true) || cs.contains (topoZ, true)

/-- The `m` bytes at `b` of a zero word at `a` of `n ≥ o + m` bytes, `a + o = b` (`zero_atQ`). -/
theorem zero_atQ {d : DataMem} {p : BitVec 64} {a b n o m : Nat} (h : WordAt d (p + BitVec.ofNat 64 a) n 0)
    (hb : a + o = b) (hm : o + m ≤ n) : WordAt d (p + BitVec.ofNat 64 b) m 0 := by
  subst hb
  rw [← addr_add]
  exact ProverX64V3Clmul.Runtime.WordAt.zero_sub h hm

/-- The poison bytes (540, 548) and the workers' count (584 to 592) are at no phase's offsets. -/
theorem phOff_not {p j : Nat} (h : j = 540 ∨ j = 548 ∨ (584 ≤ j ∧ j < 592)) : ¬PhOff p j := by
  intro hx
  rcases p with _ | _ | p
  · exact hx
  · simp only [PhOff, ProverX64V3Clmul.Runtime.PubOff] at hx; omega
  · simp only [PhOff, ProverX64V3Clmul.Runtime.PubOff, ProverX64V3Clmul.Runtime.JoinOff] at hx; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **The words `Q`'s pool keeps in every phase**, with two threads: `TOPOLOGY` with `T` threads, both locks' poison
bytes `0`, the workers' count `T`, and the workers' array not wrapping (so `24 T ≤ 2^64`). -/
theorem QPl.words (h2 : 2 ≤ T) {i : Nat} {σ : RtState} {d : DataMem} (h : QPl σ0 m0 T pool wp cell sc a i σ d) :
    TopologyAt T d ∧ WordAt d (pool + BitVec.ofNat 64 540) 1 0 ∧ WordAt d (pool + BitVec.ofNat 64 548) 1 0 ∧
      WordAt d (pool + BitVec.ofNat 64 poolWorkersLen) 8 T ∧ wp.toNat + workerBytes * T ≤ 2 ^ 64 := by
  obtain ⟨h1, -⟩ := h
  split at h1
  · obtain ⟨_, ⟨⟨htop, hpp, -⟩, -⟩, -⟩ := h1
    have hpa := (hpp h2).pool
    exact ⟨htop, zero_atQ (b := 540) hpa.2.2.2.2.1 (o := 4) rfl (by decide),
      zero_atQ (b := 548) hpa.2.2.2.2.2.1 (o := 4) rfl (by decide), hpa.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain ⟨-, d0, ⟨htop, hpp, -⟩, -, hag, hst, -⟩ := h1
    have hpa := hpp.pool
    have hw : ∀ {o n v : Nat}, o + n ≤ poolBytes → (∀ j, o ≤ j → j < o + n → ¬PhOff (qPhase i) j) →
        WordAt d0 (pool + BitVec.ofNat 64 o) n v → WordAt d (pool + BitVec.ofNat 64 o) n v :=
      fun {o n v} hon hx h0 => h0.of_agree fun j hj => by
        rw [addr_add]
        exact hag _ (by omega) (hx _ (by omega) (by omega))
    refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree htop fun j hj =>
        hst _ (.inr (.inl (.inl (ProverAsm.Commit.X64.inRange_add _ hj)))),
      hw (by decide) (fun j h1 h2 => phOff_not (.inl (by omega)))
        (zero_atQ (b := 540) hpa.2.2.2.2.1 (o := 4) rfl (by decide)),
      hw (by decide) (fun j h1 h2 => phOff_not (.inr (.inl (by omega))))
        (zero_atQ (b := 548) hpa.2.2.2.2.2.1 (o := 4) rfl (by decide)),
      hw (by decide) (fun j h1 h2 => phOff_not (.inr (.inr ⟨h1, h2⟩))) hpa.2.2.2.2.2.2.2.2.1,
      hpa.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **A leaf of `Q` under a condition on the pool no leaf meets** (`deadP`) is not taken: the
cut's `Pool` region 26 at ghost 229, the cut's own facts giving `g 229 = pool` and two threads (`hpool`), and the
pool's words as at a ready pool (`QPl.words`). -/
theorem q_leafPoolDead {A : Cut2} (hAs : stdB A = true) (hA26 : A.rs[26]? = some (229, poolBytes))
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} (hpool : ∀ σr g d, X σr g d → g 229 = pool ∧ 2 ≤ T)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held X A g st)
    {cs : List (SBool × Bool)} (hc : CondsOk (A.envAt k g st.data) cs) (hd : deadP cs = true) : False := by
  obtain ⟨σ, hσ⟩ := hA.p.2.rt
  obtain ⟨h229, h2⟩ := hpool _ _ _ hσ.2.2.2.2.2.2.2
  obtain ⟨⟨perf, eff, hpf, hef, -, hTe, hT1⟩, h540, h548, h584, hnw⟩ := QPl.words h2 hσ.2.2.2.1
  have hb26 : (A.envAt k g st.data).base 26 = pool := by
    rw [Env.base_eq (show (A.envAt k g st.data).regions[26]? = some (g 229, poolBytes) from R.regions_some hA26), h229]
  have hld : ∀ {o n v : Nat}, WordAt st.data.dmem (pool + BitVec.ofNat 64 o) n v →
      (A.envAt k g st.data).load 26 o n = BitVec.ofNat 64 v := fun {o n v} hw => by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb26]
    show BitVec.ofNat 64 (wordOf st.data.dmem (pool + BitVec.ofNat 64 o) n) = _
    rw [hw.2]
  have hS := std_of hAs
  have hT := hS.const_base rfl hA.m 11 (by decide)
  have hl21 : ∀ {o v : Nat}, WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v →
      (A.envAt k g st.data).load 21 o 8 = BitVec.ofNat 64 v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show (21 : Nat) = 10 + 11 from rfl, hT]
    show BitVec.ofNat 64 (wordOf st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8) = _
    rw [hw.2]
  have hT64 : 16 * T < 2 ^ 64 ∧ T < 2 ^ 64 := by
    unfold workerBytes at hnw
    generalize (2 : Nat) ^ 64 = N at *
    omega
  simp only [deadP, Bool.or_eq_true, List.contains_iff_mem] at hd
  rcases hd with ((((h | h) | h) | h) | h) | h
  · have := mem_of_allOf hc h
    simp only [poisonQ, poisonP, SBool.eval, Sym.eval, hld h540] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [poisonQ, poisonP, SBool.eval, Sym.eval, hld h548] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [poisonP, SBool.eval, Sym.eval, hld h540] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [poisonP, SBool.eval, Sym.eval, hld h548] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [zeroTQ, SBool.eval, Sym.eval] at this
    rw [hld (o := 584) h584] at this
    simp only [BinOp.apply, CmpOp.apply, ext_W64, low_W64, BitVec.and_self, beq_iff_eq] at this
    have h2 := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT64.2] at h2
    simp at h2
    omega
  · have := mem_of_allOf hc h
    have e0 := hl21 (o := 0) (by simpa using hpf)
    have e8 := hl21 (o := 8) hef
    simp only [topoZ, SBool.eval, Sym.eval] at this
    rw [e0, e8] at this
    simp only [BinOp.apply, CmpOp.apply, ext_W64, low_W64, beq_iff_eq,
      show shiftCount .W64 4#64 = 4 from rfl] at this
    rw [← BitVec.ofNat_add, show eff + perf = T by omega] at this
    have h2 := congrArg BitVec.toNat this
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT64.2, Nat.shiftLeft_eq,
      show T * 2 ^ 4 = 16 * T by ring, Nat.mod_eq_of_lt hT64.1] at h2
    simp at h2
    omega

end

end

end ProverAsm.Bus.X64.Products.Q
