module

public import ProverAsm.Bus.X64.Fams.Msg.Ctl
public import ProverAsm.Bus.X64.Fams.Loop

/-!
# `fold_and_message_scalar`'s task: the second search

From `ms` the message part finds the identity pairs' first run that ends past `first`: the first
search's binary search (`Fams.Search`'s `Q70`, `Q78`, `Q80`, `probe_vals`, `last_vals`) over the
identity pairs' runs (their `Vec`'s header region 14, `pairsP`), the key `first`. At every cut of the
message part (`AtM`) the task's ghosts and the stage written (`TQ`, `MQ`) hold; the message part
writes only the local area's first 712 bytes, below the stage (`tqm_keep`).

`search2`: from `ms` to `e2`, ghost 36 the count of the identity pairs' runs that end at or before
`first`.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup endsL shr1_toNat add_toNat)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 shr1 shl4 eq64 ult64 shl4_toNat)
open ProverAsm.Bus.X64.Rms (σE keeps keeps_eval)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

@[expose] public section

/-- At a cut of the message part: `Bs`, the task's ghosts, the stage written, and `Q`. -/
abbrev AtM [Host] (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (c : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) c
    (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
      TQ pairs rows index m0 g ∧ MQ values r identity index g d ∧ Q g d) g st

/-- The second search's facts: the identity pairs' runs at ghosts 61 and 62, and `Q`. -/
abbrev SP [Kraken.Labels] (identityPairs : List (Nat × Nat)) (m0 : MachineData) (Q : (Nat → BitVec 64) → Prop) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g _ => SQ identityPairs (pairsP m0) g ∧ Q g

theorem p2_kinds : kindsOk p2 (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem f2_kinds : kindsOk f2 (ksL 712 ++ [.rd]) 17 = true := by decide +kernel
theorem e2_kinds : kindsOk e2 (ksL 712) 17 = true := by decide +kernel

end

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

omit [Host] in
theorem first_toNat [Kraken.Labels] {env : Env} (h3 : (env.vars 3).toNat = index) (h : 16 * index < 2 ^ 64) :
    (first.eval env).toNat = 16 * index := by
  show (BinOp.apply .shl .W64 (env.vars 3) 4#64).toNat = _
  rw [shl4, shl4_toNat _ (by rw [h3]; exact h), h3]

/-- **The task's ghosts and the stage, kept** along a leaf of the message part that keeps ghosts 22,
32, 33 and 60. -/
theorem tqm_keep (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A B : Cut2} {loc : Nat} (hAr : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {st st' : MachineState}
    (hwf : (A.envAt k g st.data).WFRo) (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeOk2 σ A B p Sy limM = true) (hk : keeps σ [22, 32, 33, 60] = true) (tq : TQ pairs rows index m0 g)
    (mq : MQ values r identity index g st.data) :
    TQ pairs rows index m0 (gOf σ (A.envAt k g st.data)) ∧
      MQ values r identity index (gOf σ (A.envAt k g st.data)) st'.data := by
  have kv := fun j (hj : j ∈ [22, 32, 33, 60]) => keeps_eval (env := A.envAt k g st.data) hk hj
  obtain ⟨t32, t33, t60⟩ := tq
  refine ⟨⟨by rw [kv 32 (by decide)]; exact t32, by rw [kv 33 (by decide)]; exact t33,
    by rw [kv 60 (by decide)]; exact t60⟩, ?_⟩
  have e22 : stg (gOf σ (A.envAt k g st.data)) = stg g := by rw [stg, stg, kv 22 (by decide)]; rfl
  rw [MQ, kv 33 (by decide), e22]
  exact stage_keep (hm.sameOutside_within hwf (writesWithin_of hok)) mq (stage_not_limF (k := k) hpre hS hAr hf h22)

omit [Host] in
/-- The second search's runs kept by an edge that keeps ghosts 61 and 62. -/
theorem sq_var [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {ps : List (Nat × Nat)} {P : BitVec 64}
    (h61 : σ.lookup 61 = some (.var 61)) (h62 : σ.lookup 62 = some (.var 62)) (sq : SQ ps P env.vars) :
    SQ ps P (gOf σ env) := by
  rw [SQ, gOf_lookup h61, gOf_lookup h62]; exact sq

/-- **From `ms` to the second search**: done at once with no run, the last step with one, a step
with more. -/
theorem ms_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) ms
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ MQ values r identity index g d) g st) :
    Eventually C.tr (fun st' => ∃ g',
      AtM pairs rows identity values r identityPairs eq dst index S k m0 e2
        (SP identityPairs m0 (Q80 identityPairs (16 * index))) g' st' ∨
      AtM pairs rows identity values r identityPairs eq dst index S k m0 f2
        (SP identityPairs m0 (Q78 identityPairs (16 * index) (pairsP m0))) g' st' ∨
      AtM pairs rows identity values r identityPairs eq dst index S k m0 p2
        (SP identityPairs m0 (Q70 identityPairs (16 * index) (pairsP m0))) g' st') st := by
  obtain ⟨hB, tq, mq⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨eP, eL⟩ := pairs_loads (k := k) (A := ms) (loc := 712) hpre (by omega) rfl hB (d := st.data)
  obtain ⟨-, hR, -⟩ := env_pairs hpre
  have hl := hR.len
  have hL := ofNat_toNat_of (a := identityPairs.length) (by omega)
  have tm := fun {Sy : SState} {st' : MachineState} {B : Cut2} {σ : List (Nat × Sym)}
      (hm : Match (ms.envAt k g st.data) Sy st'.data) (hok : edgeOk2 σ ms B 17 Sy limM = true)
      (hk : keeps σ [22, 32, 33, 60] = true) =>
    tqm_keep (k := k) hpre hS (A := ms) (B := B) rfl hA.wf hf hB.g22 hm hok hk tq mq
  have e61 : ∀ {σ : List (Nat × Sym)}, σ.lookup 61 = some (lenS 14) →
      (gOf σ (ms.envAt k g st.data) 61).toNat = identityPairs.length := fun h => by
    rw [gOf_lookup h, show (lenS 14).eval (ms.envAt k g st.data) = _ from eL, hL]
  have e62 : ∀ {σ : List (Nat × Sym)}, σ.lookup 62 = some (ptrS 14) →
      gOf σ (ms.envAt k g st.data) 62 = pairsP m0 := fun h => by rw [gOf_lookup h]; exact eP
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [p2.i, f2.i, e2.i]) (jt := jumpTargets) wMs ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no run: the search done
    have hok : edgeOk2 σMs0 ms e2 17 wMs.S0 limM = true := σMs_0 ▸ eMs_0
    have h0 : identityPairs.length = 0 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, and64, eq64] at this
      rw [show (ms.envAt k g st.data).load 14 16 8 = _ from eL] at this
      exact ofNat_beq (by omega) (by decide) this
    obtain ⟨tq', mq'⟩ := tm hm hok (by decide)
    refine .done _ ⟨_, .inl (fstep hpre hS hA (fun h => h.1) (A := ms) (B := e2) (locA := 712) (locB := 712) rfl rfl
      ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712) e2_kinds rfl
      (fun j b len hj h => absurd (no_new (B := e2) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq) ⟨tq', mq', ⟨e61 rfl, e62 rfl⟩, ?_⟩)⟩
    rw [Q80, gOf_lookup (T := lenS 14) rfl, show (lenS 14).eval (ms.envAt k g st.data) = _ from eL, hL, h0,
      List.length_eq_zero_iff.mp h0]
    rfl
  · -- more runs: a step
    have hok : edgeOk2 σMs1 ms p2 17 wMs.S1 limM = true := σMs_1 ▸ eMs_1
    have h2 : 2 ≤ identityPairs.length := by
      have c1 := hc.1
      have c2 := hc.2.1
      simp only [SBool.eval, Sym.eval, eq64, and64] at c1 c2
      rw [show (ms.envAt k g st.data).load 14 16 8 = _ from eL] at c1 c2
      have n1 : identityPairs.length ≠ 1 := fun h => by rw [h] at c1; exact absurd c1 (by decide)
      have n0 : identityPairs.length ≠ 0 := fun h => by rw [h] at c2; exact absurd c2 (by decide)
      omega
    obtain ⟨tq', mq'⟩ := tm hm hok (by decide)
    have eh : ((halfS (lenS 14)).eval (ms.envAt k g st.data)).toNat = identityPairs.length / 2 := by
      show (BinOp.apply .shr .W64 ((ms.envAt k g st.data).load 14 16 8) 1#64).toNat = _
      rw [shr1, shr1_toNat, eL, hL]
    have e38 : (shl4S (halfS (lenS 14))).eval (ms.envAt k g st.data) =
        BitVec.ofNat 64 (16 * (identityPairs.length / 2)) := by
      apply BitVec.eq_of_toNat_eq
      show (BinOp.apply .shl .W64 ((halfS (lenS 14)).eval (ms.envAt k g st.data)) 4#64).toNat = _
      rw [shl4, shl4_toNat _ (by rw [eh]; omega), eh, ofNat_toNat_of (by omega)]
    have g38 : gOf σMs1 (ms.envAt k g st.data) 38 = BitVec.ofNat 64 (16 * (identityPairs.length / 2)) := by
      rw [gOf_lookup (T := shl4S (halfS (lenS 14))) rfl, e38]
    have g39 : gOf σMs1 (ms.envAt k g st.data) 39 = pairsP m0 + BitVec.ofNat 64 (16 * (identityPairs.length / 2)) := by
      rw [gOf_lookup (T := .bin .add .W64 (ptrS 14) (shl4S (halfS (lenS 14)))) rfl]
      show BinOp.apply .add .W64 ((ms.envAt k g st.data).load 14 8 8) ((shl4S (halfS (lenS 14))).eval _) = _
      rw [add64, eP, e38]
    have g37 : (gOf σMs1 (ms.envAt k g st.data) 37).toNat = identityPairs.length := by
      rw [gOf_lookup (T := lenS 14) rfl, show (lenS 14).eval (ms.envAt k g st.data) = _ from eL, hL]
    have g36 : (gOf σMs1 (ms.envAt k g st.data) 36).toNat = identityPairs.length / 2 := by
      rw [gOf_lookup (T := halfS (lenS 14)) rfl, eh]
    have g35 : (gOf σMs1 (ms.envAt k g st.data) 35).toNat = identityPairs.length / 2 := by
      rw [gOf_lookup (T := halfS (lenS 14)) rfl, eh]
    have g34 : (gOf σMs1 (ms.envAt k g st.data) 34).toNat = 0 := rfl
    have sq : SQ identityPairs (pairsP m0) (gOf σMs1 (ms.envAt k g st.data)) := ⟨e61 rfl, e62 rfl⟩
    refine .done _ ⟨_, .inr (.inr (fstep hpre hS hA (fun h => h.1) (A := ms) (B := p2) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712 ++ [.rd]) p2_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq'.2.2 sq.2 (by rw [g39, g38]))
      (fun q hq => by cases hq)
      ⟨tq', mq', sq, ?_, by omega, by omega, by omega, by rw [g38, g36], by rw [g39, g38]⟩))⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := p2) rfl hj h
      rw [g39]
      exact ⟨run_inK hR (by omega), by decide⟩
    · rw [g34, g37]
      have := bs_init (l := endsL identityPairs) (16 * index) (by simp [endsL]; omega)
      simpa [endsL] using this
  · -- one run: the last step
    have hok : edgeOk2 σMs2 ms f2 17 wMs.S2 limM = true := σMs_2 ▸ eMs_2
    have h1 : identityPairs.length = 1 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq64] at this
      rw [show (ms.envAt k g st.data).load 14 16 8 = _ from eL] at this
      exact ofNat_beq (by omega) (by decide) (by simpa using this)
    obtain ⟨tq', mq'⟩ := tm hm hok (by decide)
    have g39 : gOf σMs2 (ms.envAt k g st.data) 39 = pairsP m0 + BitVec.ofNat 64 (16 * 0) := by
      rw [gOf_lookup (T := .bin .add .W64 (ptrS 14) (.lit 0)) rfl]
      show BinOp.apply .add .W64 ((ms.envAt k g st.data).load 14 8 8) (BitVec.ofNat 64 0) = _
      rw [add64, eP]
    have g38 : gOf σMs2 (ms.envAt k g st.data) 38 = 0#64 := rfl
    have g36 : (gOf σMs2 (ms.envAt k g st.data) 36).toNat = 0 := rfl
    have sq : SQ identityPairs (pairsP m0) (gOf σMs2 (ms.envAt k g st.data)) := ⟨e61 rfl, e62 rfl⟩
    refine .done _ ⟨_, .inr (.inl (fstep hpre hS hA (fun h => h.1) (A := ms) (B := f2) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712 ++ [.rd]) f2_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq'.2.2 sq.2 (by rw [g39, g38]))
      (fun q hq => by cases hq) ⟨tq', mq', sq, ?_, by rw [g38, g36], by rw [g39, g38]⟩))⟩
    · obtain ⟨rfl, rfl, rfl⟩ := one_new (B := f2) rfl hj h
      rw [g39]
      exact ⟨run_inK hR (by omega), by decide⟩
    · rw [g36]
      have := bs_init (l := endsL identityPairs) (16 * index) (by simp [endsL, h1])
      simpa [endsL, h1] using this

/-- **A step of the second search**: another step, its size smaller, or the last step. -/
theorem p2_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 p2
      (SP identityPairs m0 (Q70 identityPairs (16 * index) (pairsP m0))) g st) :
    Eventually C.tr (fun st' => ∃ g',
      (AtM pairs rows identity values r identityPairs eq dst index S k m0 p2
        (SP identityPairs m0 (Q70 identityPairs (16 * index) (pairsP m0))) g' st' ∧ (g' 37).toNat < (g 37).toNat) ∨
      AtM pairs rows identity values r identityPairs eq dst index S k m0 f2
        (SP identityPairs m0 (Q78 identityPairs (16 * index) (pairsP m0))) g' st') st := by
  obtain ⟨hB, tq, mq, sq, hq⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨h16, hp59, -, -⟩ := sizes hpre
  obtain ⟨-, hR, -⟩ := env_pairs hpre
  let env := p2.envAt k g st.data
  obtain ⟨more, last⟩ := probe_vals (env := env) (g := g) (key := first) rfl hpre.2.2.2.2.2.1 hR.len hq sq.2
    (first_toNat (g3_index hpre hf) (by omega))
    (fun j hj e => probe_end (k := k) (B := p2) hpre (by omega) rfl hB hR hj
      (by rw [hq.2.2.2.2.2, hq.2.2.2.2.1, hq.2.2.2.1, ← e]))
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [p2.i, f2.i]) (jt := jumpTargets) wP2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hok : edgeOk2 σP2a p2 p2 17 wP2.S0 limM = true := σP2_0 ▸ eP2_0
    obtain ⟨hq', hlt, jm, hjm, e39⟩ := more hc.1 (gOf σP2a env) (gOf_lookup rfl) (gOf_lookup rfl) (gOf_lookup rfl)
      (gOf_lookup rfl) (gOf_lookup rfl) (gOf_lookup rfl)
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := p2) rfl hA.wf hf hB.g22 hm hok (by decide) tq mq
    have sq' := sq_var (σ := σP2a) (env := env) rfl rfl sq
    refine .done _ ⟨_, .inl ⟨fstep hpre hS hA (fun h => h.1) (A := p2) (B := p2) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712 ++ [.rd]) p2_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq'.2.2 sq'.2 hq'.2.2.2.2.2)
      (fun q hq => by cases hq) ⟨tq', mq', sq', hq'⟩, hlt⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := one_new (B := p2) rfl hj h
    rw [e39]
    exact ⟨run_inK hR hjm, by decide⟩
  · have hok : edgeOk2 σP2b p2 f2 17 wP2.S1 limM = true := σP2_1 ▸ eP2_1
    obtain ⟨hq', jm, hjm, e39⟩ := last hc.1 (gOf σP2b env) (gOf_lookup rfl) (gOf_lookup rfl) (gOf_lookup rfl)
    obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := p2) rfl hA.wf hf hB.g22 hm hok (by decide) tq mq
    have sq' := sq_var (σ := σP2b) (env := env) rfl rfl sq
    refine .done _ ⟨_, .inr (fstep hpre hS hA (fun h => h.1) (A := p2) (B := f2) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) (ksL 712 ++ [.rd]) f2_kinds rfl
      (fun j b len hj h => ?_) (fun hB' => probe_alias rfl rfl hB' tq'.2.2 sq'.2 hq'.2.2)
      (fun q hq => by cases hq) ⟨tq', mq', sq', hq'⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := one_new (B := f2) rfl hj h
    rw [e39]
    exact ⟨run_inK hR hjm, by decide⟩

/-- **The second search's last step**: done, ghost 36 the count of the identity pairs' runs that end
at or before `first`. -/
theorem f2_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 f2
      (SP identityPairs m0 (Q78 identityPairs (16 * index) (pairsP m0))) g st) :
    Eventually C.tr (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 e2
      (SP identityPairs m0 (Q80 identityPairs (16 * index))) g' st') st := by
  obtain ⟨hB, tq, mq, sq, hq⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨h16, hp59, -, -⟩ := sizes hpre
  obtain ⟨-, hR, -⟩ := env_pairs hpre
  let env := f2.envAt k g st.data
  have hfin := last_vals (env := env) (g := g) (key := first) rfl hpre.2.2.2.2.2.1 hR.len hq
    (first_toNat (g3_index hpre hf) (by omega))
    (fun j hj e => probe_end (k := k) (B := f2) hpre (by omega) rfl hB hR hj (by rw [hq.2.2, hq.2.1, ← e]))
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := [e2.i]) (jt := jumpTargets) wF2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 σF2a f2 e2 17 wF2.S0 limM = true := σF2_0 ▸ eF2_0
  obtain ⟨tq', mq'⟩ := tqm_keep (k := k) hpre hS (A := f2) rfl hA.wf hf hB.g22 hm hok (by decide) tq mq
  refine .done _ ⟨_, fstep hpre hS hA (fun h => h.1) (A := f2) (B := e2) (locA := 712) (locB := 712)
    rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
    (by decide) (by decide) (by decide) (ksL 712) e2_kinds rfl
    (fun j b len hj h => absurd (no_new (B := e2) rfl hj h) id) (fun hB' => task_alias rfl hB' tq'.2.2)
    (fun q hq => by cases hq) ⟨tq', mq', sq_var (σ := σF2a) (env := env) rfl rfl sq, ?_⟩⟩
  rw [Q80, gOf_lookup (T := finS first) rfl]
  exact hfin

/-- **The second search**: from `ms` to `e2`, ghost 36 the count of the identity pairs' runs that end
at or before `first`. -/
theorem search2 (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) ms
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ MQ values r identity index g d) g st) :
    Eventually C.tr (fun st' => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0 e2
      (SP identityPairs m0 (Q80 identityPairs (16 * index))) g' st') st := by
  have steps : ∀ {n : Nat} {st : MachineState}, (∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0
      p2 (SP identityPairs m0 (Q70 identityPairs (16 * index) (pairsP m0))) g st ∧ n = (g 37).toNat) →
      Eventually C.tr (fun st => ∃ g', AtM pairs rows identity values r identityPairs eq dst index S k m0
        f2 (SP identityPairs m0 (Q78 identityPairs (16 * index) (pairsP m0))) g' st) st := by
    refine loop (fun n st => ∃ g, AtM pairs rows identity values r identityPairs eq dst index S k m0 p2
      (SP identityPairs m0 (Q70 identityPairs (16 * index) (pairsP m0))) g st ∧ n = (g 37).toNat) ?_
    rintro _ _ ⟨g, hA, rfl⟩
    refine (p2_step hp hpre hS hA).monoR fun _ ⟨g', h⟩ => ?_
    rcases h with ⟨hA', hlt⟩ | hA'
    · exact .inr ⟨_, hlt, g', hA', rfl⟩
    · exact .inl ⟨g', hA'⟩
  refine (ms_step hp hpre hS hA).bindR fun _ ⟨g1, h1⟩ => ?_
  rcases h1 with h | h | h
  · exact .done _ ⟨g1, h⟩
  · exact f2_step hp hpre hS h
  · exact (steps ⟨g1, h, rfl⟩).bindR fun _ ⟨g2, h2⟩ => f2_step hp hpre hS h2

end

end ProverAsm.Bus.X64.Fams
