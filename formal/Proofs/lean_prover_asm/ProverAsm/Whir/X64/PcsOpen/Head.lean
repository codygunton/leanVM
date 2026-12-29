module

public import ProverAsm.Whir.X64.PcsOpen.Loop
import all ProverAsm.Whir.X64.PcsOpen.Edges

/-!
# `pcs::open`: the claims' buffer

From cut 123 to cut 221. The two error leaves of the levels are dead: the lists have one length (`slot_length`), and a
capacity is not -1. The code then allocates the buffer of `n + 1` claims (`to_c169`) and runs the loop
(`claims_step`).

The code has one more stop here: a capacity overflow, when the size of the copies is above `isize::MAX`. `hCap` gives it
as one of the stops `Stp`, for more than `maxClaims` claims only.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- The code's test of the number of claims. -/
theorem few_iff {n : Nat} (hn : n < 2 ^ 64) {b : Bool}
    (h : (CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 164703072086692424) ||
      CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 164703072086692424)) = b) :
    b = true ↔ n ≤ maxClaims := by
  rw [← h, Bool.or_eq_true, eq64 rfl]
  have h1 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 164703072086692424) = true ↔
      n < 164703072086692424 := by
    show (low .W64 (BitVec.ofNat 64 n)).ult (low .W64 (BitVec.ofNat 64 164703072086692424)) = true ↔ _
    rw [low64, low64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      Nat.mod_eq_of_lt (by decide)]
  have h2 : BitVec.ofNat 64 n = BitVec.ofNat 64 164703072086692424 ↔ n = 164703072086692424 := by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by decide)] at this
    · intro he
      rw [he]
  rw [h1, h2]
  unfold maxClaims
  omega

section
variable [Host] {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat}
  {Stp : MachineState → Prop}

/-- **The capacity overflow's leaf** goes to the call of `raw_vec::handle_error`. -/
theorem overflow_leaf (hp : NativeRustcX64.Placed code k) (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : AtC a m0 k c123 P g st) (hm : Match (c123.envAt k g st.data) w123.S3 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 156)) :
    Eventually (step1 Host.exe) (fun st2 => st2.pc = Kraken.label! rawVecHandleErrorLabel) st1 := by
  have hcA : cutOk c123 = true := by decide +kernel
  have hB : At2 k m0 336 (Out a m0) NoH (stopC 156 160 []) (fun _ _ => True) (gOf [] (c123.envAt k g st.data)) st1
      (rtRel (Out a m0)) := by
    refine hA.next_out (B := stopC 156 160 []) (H' := NoH) (σ := []) (p := 1) (lim := [dF]) hm hpc e156
      (fresh2_none (B := stopC 156 160 []) (Nat.le_refl 1)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun q hq => ?_) trivial
    refine cov_out hE hS (old := []) (fun _ h => absurd h List.not_mem_nil) (g := g) (A := c123) rfl rfl
      (List.mem_singleton_self _) (fun q hq => (limOk_spec (g := g) hcA (L := c123.dirty ++ [dF])
        (by decide +kernel) hq).imp id fun ⟨h0, b, n, hr, hn⟩ b' n' hr' => ?_) q hq
    rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨hn, hA.wf.noWrap _ _ _ hr, fun i hi => (hA.born _ h0 _ _ hr i hi).symm.imp
      (fun h => .inr (.inl (by rw [h]; rfl))) id⟩
  exact hB.walk hp w156 ⟨rfl, trivial⟩ ⟨fun st2 ⟨_, _, hpc2⟩ => .done _
    (hpc2.call_stop (Stp := fun st => st.pc = Kraken.label! rawVecHandleErrorLabel) fun _ h => h), trivial⟩

/-- The facts at 169. -/
def Q169 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Lad a g ∧ g 46 = BitVec.ofNat 64 (a.rest.length + 1) ∧ a.rest.length ≤ maxClaims ∧
    g 47 = BitVec.ofNat 64 (wordOf m0.dmem (off a.committed proverDataBytes) 8) ∧ g 48 = a.zBuf ∧
    g 49 = BitVec.ofNat 64 a.μ ∧ g 50 = 0 ∧
    Got rt S σ0 m0 (g 45) (56 * (a.rest.length + 1)) [RB g, FB g] (cfgTxt a g) d

/-- The words of the old out-of-domain claim in the `Committed`. -/
theorem ood_words (hE : Entry rt S σ0 a m0) :
    UsizeAt m0.dmem (off a.committed 168) (wordOf m0.dmem (off a.committed proverDataBytes) 8) ∧
      UsizeAt m0.dmem (off a.committed 176) a.zBuf.toNat ∧ UsizeAt m0.dmem (off a.committed 184) a.μ ∧
      UsizeAt m0.dmem (off a.committed 192) 0 ∧ BytesAt m0.dmem (off a.committed 200) a.v.toBytes ∧
      EsAt m0.dmem a.zBuf a.z ∧ a.zBuf ≠ 0 ∧ a.μ ≤ wordOf m0.dmem (off a.committed proverDataBytes) 8 := by
  obtain ⟨-, -, ⟨⟨⟨c, h1, h2, h3, h4, -, h5, -⟩, h6⟩, h7, h8⟩, -, -⟩ := hE.com
  have hw : wordOf m0.dmem (off a.committed proverDataBytes) 8 = c := (wordAt_of_usizeAt h1).2
  rw [hw]
  rw [off_off] at h2 h3 h7 h8
  have hz := hE.zlen
  have h3' : UsizeAt m0.dmem (off a.committed 184) a.z.length := h3
  have h4' : a.z.length ≤ c := h4
  rw [hz] at h3' h4'
  exact ⟨h1, h2, h3', h7, h8, h6, h5, h4'⟩

/-- **The code from 123**: `malloc` returns the claims' buffer or null, or the size overflows. -/
theorem to_c169 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0)
    (hCap : ¬a.rest.length ≤ maxClaims → ∀ st : MachineState, st.pc = Kraken.label! rawVecHandleErrorLabel → Stp st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c169 (Q169 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  have hN := claims_noWrap hE
  obtain ⟨hc, hr8, hf8, h42, c, h0, h8, hlc, h43, h44, hH⟩ := hA.p
  have e24 : g 24 = g 42 := by
    rw [hc.cnt, h42, slot_length hE.adm]
    rfl
  have g8 := ghost8 hE hA.fixed
  have hc43 : (g 43).toNat = c := by rw [h43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hL : Lad a g := ⟨hc, hr8, hf8, h42, by rw [hc43]; exact ⟨h0, h8, hlc⟩, by rw [h43, h44]⟩
  have hbl : [(g 40, 8 * c), (g 41, 8 * c)] = [RB g, FB g] := by
    unfold RB FB
    rw [hL.fcap, hc43]
  rw [hbl] at hH
  refine hA.walk hp w123 ⟨trivial, trivial, rfl, trivial, trivial⟩ ⟨fun st1 ⟨_, hcd, _⟩ => ?_,
    fun st1 ⟨_, hcd, _⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have h : (!CmpOp.eq.apply .W64 (g 24) (g 42)) = true := hcd.1
    rw [(eq64 (x := g 24) (y := g 42) rfl).mpr e24] at h
    cases h
  · have h := (eq64 hcd.1).mp rfl
    have h' : g 43 = BitVec.ofNat 64 18446744073709551615 := h
    have := congrArg BitVec.toNat h'
    rw [hc43, BitVec.toNat_ofNat] at this
    omega
  · have hcd1 : (CmpOp.ult.apply .W64 (g 8) (BitVec.ofNat 64 164703072086692424) ||
        CmpOp.eq.apply .W64 (g 8) (BitVec.ofNat 64 164703072086692424)) = true := hcd.1
    rw [g8] at hcd1
    have hfew := (few_iff (by omega) hcd1).mp rfl
    have hfew' : a.rest.length ≤ 164703072086692424 := hfew
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (56 * (a.rest.length + 1)) := by
      refine (hm.regs .rdi _ rdi123).trans ?_
      show BinOp.mul.apply .W64 (BinOp.add.apply .W64 (g 8) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 56) = _
      rw [mul64, add64, g8, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]
    have hrdiN : (reg st1.data .rdi).toNat = 56 * (a.rest.length + 1) := by
      rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hb : BornIn c123 g [RB g, FB g] := .nil rfl
    have hH1 := frame_heap hE hS (fun _ h => no_old h) hA hm (lim := [dF]) (by decide +kernel) hH
    refine (malloc_call (Stp := Stp) (P' := Q169 rt S σ0 a m0) (B := c169) (σ := σ169) hmal hSg hE
      (fun _ h => no_old h) hA hm hpc rfl e169 (by decide +kernel) hH1 hb (by rw [hrdiN]; omega) fun d2 h => ?_).mono
        fun _ h => h.imp_left fun h => ⟨_, h⟩
    have hg : ∀ j < 45, gC σ169 [(.rax, 45)] [] (c123.envAt k g st.data) d2 j = g j := fun j hj =>
      gC_lt (n := 45) (by decide) (by decide) hj
    obtain ⟨u1, u2, u3, u4, -⟩ := ood_words hE
    have hb1 : (c123.envAt k g st.data).base 1 = a.committed := (Env.base_eq (n := 240) (by
      show (c123.regions g)[1]? = _
      rfl)).trans ((hA.fixed.regs .rsi).trans hE.rsi)
    have mem : (a.committed, committedBytes) ∈
        [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by simp
    have u : ∀ {o v : Nat}, o + 8 ≤ committedBytes → UsizeAt m0.dmem (off a.committed o) v →
        (c123.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := fun ho hu =>
      load_usize hb1 (mine_usize hE hS (fun _ h => no_old h) hH mem ho hu)
    refine ⟨fresh2_none (Nat.le_refl 6), fun q hq => by cases hq, hL.congr hg, ?_, hfew, u (by decide) u1, ?_,
      u (by decide) u3, u (by decide) u4, ?_⟩
    · show (rv w123.S2 .r15).eval (c123.envAt k g st.data) = _
      rw [r15_123]
      show BinOp.add.apply .W64 (g 8) (BitVec.ofNat 64 1) = _
      rw [add64, g8, ← BitVec.ofNat_add]
    · exact (u (by decide) u2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    · have e1 : ∀ g' : Nat → BitVec 64, (∀ j < 45, g' j = g j) → RB g' = RB g ∧ FB g' = FB g ∧ cfgTxt a g' = cfgTxt a
        g :=
        fun g' h => by
          unfold RB FB cfgTxt
          rw [h 40 (by decide), h 41 (by decide), h 43 (by decide), h 44 (by decide)]
          exact ⟨rfl, rfl, rfl⟩
      obtain ⟨e1, e2, e3⟩ := e1 _ hg
      rw [e1, e2, e3]
      rw [hrdiN] at h
      exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2 3 (by decide) (by omega), h3⟩
  · have hcd1 : (CmpOp.ult.apply .W64 (g 8) (BitVec.ofNat 64 164703072086692424) ||
        CmpOp.eq.apply .W64 (g 8) (BitVec.ofNat 64 164703072086692424)) = false := hcd.1
    rw [g8] at hcd1
    have hfew : ¬a.rest.length ≤ maxClaims := fun h => absurd ((few_iff (by omega) hcd1).mpr h) (by decide)
    exact (overflow_leaf hp hE hS hA hm hpc).mono fun st h => .inr (hCap hfew st h)

/-- **From 169**: no claims, or the loop's head at the first one. -/
theorem from_c169 (hp : NativeRustcX64.Placed code k) (hS : 336 ≤ S) (hE : Entry rt S σ0 a m0)
    (hStp : ∀ st, AllocStop st → Stp st) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c169 (Q169 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ((∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨
      0 < a.rest.length ∧ ∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 0) g st) ∨ Stp st) st := by
  have hN := claims_noWrap hE
  obtain ⟨hL, h46, hfew, h47, h48, h49, h50, hG⟩ := hA.p
  have g8 := ghost8 hE hA.fixed
  have hz : ∀ {b : Bool}, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (g 8) (g 8)) (BitVec.ofNat 64 0) = b →
      (b = true ↔ a.rest.length = 0) := fun h => by
    rw [test_zero h, g8]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    · intro he
      rw [he]
      rfl
  refine hA.walk hp w169 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_,
    fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact (stop_leaf hp hE hS hA (by decide +kernel) hm hpc e371 w371 (.inr ⟨rfl, by decide +kernel⟩)).mono
      fun _ h => .inr (hStp _ h)
  all_goals
    obtain ⟨h0, -⟩ | ⟨h0, hal, hH⟩ := hG
    · exact absurd ((test_zero hcd.2.1).mpr h0) (by decide)
    have hc : Conf a m0 g := ⟨hL, hal, h46, hfew, h47, h48, h49, h50⟩
    have hH1 : HeapAt rt S σ0 m0 [] (Bl a g []) (Tx a g []) st1.data :=
      frame_heap hE hS (fun _ h => no_old h) hA hm (lim := [dF]) (by decide +kernel) hH
    have hq : Copied a [] 0 := ⟨rfl, rfl, fun _ h => by cases h⟩
  · have h0 : a.rest.length = 0 := (hz hcd.1).mp rfl
    exact .done _ (.inl (.inl ⟨_, next (P' := Q221 rt S σ0 a m0) (B := c221) (σ := []) hE hS hA hm hpc e221a
      (by decide +kernel) (fresh2_none (Nat.le_refl 6)) (fun q hq => by cases hq)
        ⟨hc.congr fun _ _ => rfl, [], h0 ▸ hq, hH1⟩⟩))
  · have h0 : 0 < a.rest.length := Nat.pos_of_ne_zero fun h => absurd ((hz hcd.1).mpr h) (by decide)
    have hg : ∀ j < 51, gOf σ198a (c169.envAt k g st.data) j = g j := fun j hj => gOf_lt (n := 51) (by decide) hj
    have hL' : LoopAt a 0 (gOf σ198a (c169.envAt k g st.data)) := by
      refine ⟨rfl, rfl, ?_, ?_⟩
      · exact (ghost2 hE hA.fixed).trans (BitVec.add_zero _).symm
      · rw [hg 45 (by decide)]
        exact (BitVec.add_zero (g 45)).symm
    have hH2 : HeapAt rt S σ0 m0 [] (Bl a (gOf σ198a (c169.envAt k g st.data)) [])
        (Tx a (gOf σ198a (c169.envAt k g st.data)) []) st1.data := by
      rw [Bl_congr hg, Tx_congr hg]
      exact hH1
    exact .done _ (.inl (.inr ⟨h0, _, next (P' := Q198 rt S σ0 a m0 0) (B := c198) (σ := σ198a) hE hS hA hm hpc e198a
      (by decide +kernel) (fresh_loop hE hS hA (by decide +kernel) (fun j hj => hg j (by omega)) hH2 mem_CB h0 hL')
      (al_loop rfl ((hg 2 (by decide)).trans (ghost2 hE hA.fixed)) hL') ⟨hc.congr hg, hL', [], hq, hH2⟩⟩))

/-- **From the ladder to the copied claims.** -/
theorem claims_step (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec Sg)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hStp : ∀ st, AllocStop st → Stp st)
    (hCap : ¬a.rest.length ≤ maxClaims → ∀ st : MachineState, st.pc = Kraken.label! rawVecHandleErrorLabel → Stp st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st := by
  refine Eventually.bind (to_c169 hp hmal hSg hE hCap hA) fun st h => ?_
  obtain ⟨g, hA⟩ | h := h
  · refine Eventually.bind (from_c169 hp (by omega) hE hStp hA) fun st h => ?_
    obtain (h | ⟨h0, g, hA⟩) | h := h
    · exact .done _ (.inl h)
    · exact claims_loop hp hmal hcpy hSg hE hStp _ 0 h0 (Nat.le_of_eq (Nat.zero_add _).symm) hA
    · exact .done _ (.inr h)
  · exact .done _ (.inr h)

end

end

end ProverAsm.Whir.X64.PcsOpen
