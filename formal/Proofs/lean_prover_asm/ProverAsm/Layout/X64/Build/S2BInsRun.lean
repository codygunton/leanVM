module

public import ProverAsm.Layout.X64.Build.S2BIns

/-!
# `split_stack` (S2), its placements' sort: the insertion sort's run

- `insFinish`: pair `i` written in the hole, on to `cO` at `i + 1` or to the join;
- `cO_step`, `cI_step`, `cI2_step`, `c1418_step`;
- `ins_run`: from `cO` to the join; `sort_run`: from `cSort` to the join.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Sort (ElemsAt TripleAt)
open ProverAsm.Model.Sort
open ProverAsm.Model.Witness.Columns (placedCols placedOrder)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

theorem cO_rs : cO.rs = rsB [(190, 48)] := rfl
theorem cO_dirty : cO.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)] := rfl
theorem cO_alookup : cO.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []
theorem cO_dirtyIn : dirtyIn cO = true := by decide +kernel
theorem cI_rs : cI.rs = rsB [(195, 48)] := rfl
theorem cI_dirty : cI.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)] := rfl
theorem cI_alookup : cI.aliases.lookup inTaskS = some (4, 0) := rfl
theorem cI_dirtyIn : dirtyIn cI = true := by decide +kernel
theorem cI2_rs : cI2.rs = rsB [(197, 48)] := rfl
theorem cI2_dirty : cI2.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)] := rfl
theorem cI2_alookup : cI2.aliases.lookup inTaskS = some (4, 0) := rfl
theorem cI2_dirtyIn : dirtyIn cI2 = true := by decide +kernel
theorem c1418_rs : c1418.rs = rsB [(166, 48)] := rfl
theorem c1418_dirty : c1418.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)] := rfl
theorem c1418_alookup : c1418.aliases.lookup inTaskS = some (4, 0) := rfl
theorem c1418_dirtyIn : dirtyIn c1418 = true := by decide +kernel
theorem ins_born : rD + 2 ∈ cO.born ∧ rD + 2 ∈ cI.born ∧ rD + 2 ∈ cI2.born ∧ rD + 2 ∈ c1418.born := by decide

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {g : Nat → BitVec 64} {st st1 : MachineState}
  {Stp : MachineState → Prop}

/-- After pair `i`: the outer loop at `i + 1`, or the join. -/
def InsNext (cold : Option Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (tb : BitVec 64)
    (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  (∃ g L, AtQ cold rt S σs T pool wp cell sc a k tb m0 cO (XO σs m0 a (i + 1) L) g st) ∨
    ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g st

/-- **Pair `i` in its place** after the walk from `A`: on to the outer loop at `i + 1`, or past the last pair to the
join. -/
theorem insFinish (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {tgt : Nat → Option EdgeB}
    {ys : List (Nat × Nat)} (hAr : A.rs = rsB ys) (hAd : A.dirty = dirtyS2 true true ++ [(rD + 2, 0, 48)])
        (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hAin : dirtyIn A = true) {X : (Nat → BitVec 64) → RtState →
        MachineData → Prop}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st) (hb : ∀ σ, X g σ st.data →
    BlksB σs m0 (A.envAt k g st.data) [(rD + 2, 0, 48)] g σ st.data)
    (hX : ∀ σ, X g σ st.data → SortAt σs m0 a g σ st.data) {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hl : leafOkB A tgt (limS2 A) lf = true) (hpc : Stop.Ok (A.envAt k g st.data) k st1 lf.stop)
        (htj : tgt 907 = some e907) (hto : tgt 1430 = some eO)
    {i : Nat} {L : List Tri} (hel : ElemsAt TripleAt 24 st1.data.dmem (g 166) L) (hp : L.Perm (trisOf a))
        (hi : i < L.length)
    (hs : (L.take (i + 1)).Pairwise (fun x y => x.2.2 ≤ y.2.2)) (h191 : g 191 = BitVec.ofNat 64 (24 * i))
    (h192 : g 192 = g 166 + BitVec.ofNat 64 (24 * L.length)) {v : Sym}
    (hv : v.eval (A.envAt k g st.data) = g 166 + BitVec.ofNat 64 (24 * i))
    (hf : (edgeTo A tgt lf 907 [(165, .label ".LCPI325_1")] (rD + 2) = true ∧ i + 1 = L.length) ∨
      (edgeTo A tgt lf 1430 [(190, v), (191, .bin .add .W64 (.lit 24) (.var 191))]
          (rD + 2) = true ∧ i + 1 ≠ L.length)) :
    InsNext cold rt S σs T pool wp cell sc a k tb m0 i st1 := by
  rcases hf with ⟨hE, hi'⟩ | ⟨hE, hi'⟩
  · obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := e907) htj hl hE (by decide)
    rw [hst] at hpc
    exact .inr (joinEdge h hS8 hAr hAd hAa hAin hA hb hm hpc hσ hpB hok hcov hX (ins_all h.carveOk hp (hi' ▸ hs)) hel)
  · obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := eO) hto hl hE (by decide)
    rw [hst] at hpc
    obtain ⟨-, -, σ, -, -, hx⟩ := id hA.p
    have hlen : L.length = (placedCols a.layout.placements).length := by rw [hp.length_eq, List.length_map]
    have hcap := (hX σ hx).2.2.2.1
    have hgv := σIs_gOf hσ (A.envAt k g st.data)
    have he := g_low 190 (env := A.envAt k g st.data) hσ rfl
    have h166 := he 166 (by omega)
    have h2 : TwoAt (gOf (σB eO lf.S) (A.envAt k g st.data)) 190 i := by
      refine ⟨?_, ?_⟩
      · rw [h166]
        exact (hgv 190).trans hv
      · rw [he 167 (by omega)]
        show i + 2 ≤ (g 167).toNat
        omega
    refine .inl ⟨_, L, insEdge (e := eO) (r := 190) (p := i) (ax := []) (X' := XO σs m0 a
        (i + 1) L) h hS8 hAr hAd hAl hAa hAin cO_rs rfl rfl
      ins_born.1 hA hb hX hm hpc (fun q hq => by rw [List.mem_singleton.mp hq]; show 93 ≤ 190; decide) hpB hok hcov rfl
      (fun j hj => he j (by omega)) h2 (fun _ h => absurd h List.not_mem_nil) fun σ' hS' _ => ⟨hS', ?_, hp, by omega,
          by omega, hs, h2, ?_, ?_⟩⟩
    · rw [h166]
      exact hel
    · refine (hgv 191).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 191) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h191, ← BitVec.ofNat_add, show 24 + 24 * i = 24 * (i + 1) by omega]
    · rw [h166]
      exact (hgv 192).trans h192

/-- **The outer loop's head**: pair `i` in place, or out and the inner loop. -/
theorem cO_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {i : Nat} {L : List Tri}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 cO (XO σs m0 a i L) g st) :
    Eventually (step1 Host.exe) (fun st2 => InsNext cold rt S σs T pool wp cell sc a k tb m0 i st2 ∨
      ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 cI (XI σs m0 a i i L (L.getD i default)) g st2) st := by
  refine walkStepB hp hA wOG_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  obtain ⟨-, -, σ, -, -, hS, hel, hperm, hi1, hi, hs, h2, h191, h192⟩ := id hA.p
  have hlen : L.length = (placedCols a.layout.placements).length := by rw [hperm.length_eq, List.length_map]
  have hcap := hS.2.2.2.1
  have hcap2 := hS.2.2.2.2.2.1
  set env := cO.envAt k g st.data with henv
  have hbase : env.base (rD + 2) = g 166 + BitVec.ofNat 64 (24 * (i - 1)) := (two_base cO_rs g st.data k).trans h2.1
  have hW0 := triW_of (env := env) (c := i - 1) (o := 0) hbase hel (by omega) rfl
  have hW1 := triW_of (env := env) (c := i) (o := 24) hbase hel hi (by omega)
  have hge : insGeC.eval env = !decide ((L.getD i default).2.2 < (L.getD (i - 1) default).2.2) := by
    simp only [insGeC, SBool.eval, CmpOp.apply, low_W64]
    rw [show (Sym.load (rD + 2) 40 8).eval env = _ from hW1.2.2.1,
        show (Sym.load (rD + 2) 16 8).eval env = _ from hW0.2.2.1,
      ult_ofNat hW1.2.2.2.2.2 hW0.2.2.2.2.2]
  have hp48 : env.base (rD + 2) + BitVec.ofInt 64 48 = g 166 + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [hbase, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, addr_add,
        show 24 * (i - 1) + 48 = 24 * (i + 1) by omega]
  have hend : insEndO.eval env = decide (i + 1 = L.length) := by
    simp only [insEndO, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [hp48, show env.vars 192 = g 192 from rfl, h192, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
        BitVec.add_right_inj,
      ofNat_inj (by omega) (by omega)]
    omega
  have hb : ∀ σ, XO σs m0 a i L g σ st.data → BlksB σs m0 env [(rD + 2, 0,
      48)] g σ st.data := fun σ hx => (hx.1.two (k := k) cO_rs hx.2.2.2.2.2.2.1).1
  have hw : writesWithin lf.S (limS2 cO) = true := by
    rcases leafOkB_cases hl with ⟨j, hs', hi, -⟩ | ⟨j, e, -, -, -, hok, -⟩ | ⟨l, e, hs', -⟩
    · exfalso
      unfold fO edgeTo atI at hf
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hs', Stop.at.injEq] at hf
      rcases hf.2 with ((h1 | h1) | h1) <;> · rw [h1.1.1.1] at hi; exact absurd hi (by decide)
    · exact writes_of_edgeOk2 hok
    · exfalso
      unfold fO edgeTo atI at hf
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf.2 with ((h1 | h1) | h1) <;> · rcases hs' with hs' | hs' <;> · rw [hs'] at h1; cases h1.1.1.1
  unfold fO at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨hn, hf⟩ := hf
  have hel1 := ins_keep h hS8 hA cO_rs cO_dirty hS h2 hm hw hn hel (by omega)
  have hself := holeAt_self (L := L) hi
  have hv : (Sym.bin .sub .W64 (.ptr (rD + 2) 48) (.lit 24)).eval env = g 166 + BitVec.ofNat 64 (24 * i) := by
    show BinOp.apply .sub .W64 (env.base (rD + 2) + BitVec.ofInt 64 48) (BitVec.ofNat 64 24) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hp48, off_back _ (by omega), show 24 * (i + 1) - 24 = 24 * i by omega]
  have hin : insGeC.eval env = true → (L.take (i + 1)).Pairwise (fun x y => x.2.2 ≤ y.2.2) := fun hg => by
    have := (ins_done hperm hi (Nat.le_refl i) hs (fun _ => by
      rw [hge] at hg
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hg
      exact hg) fun r h1 h2 => absurd h1 (by omega)).2.2
    rwa [hself] at this
  rcases hf with (⟨hE, hC⟩ | ⟨hE, hC⟩) | ⟨hE, hC⟩
  · obtain ⟨hC1, hC2⟩ := hasC_two hC
    have h3 := cond_of hc hC2
    rw [hend, decide_eq_false_iff_not] at h3
    exact .done _ (.inl (insFinish h hS8 cO_rs cO_dirty rfl cO_alookup cO_dirtyIn hA hb
        (fun _ hx => hx.1) hm hl hpc rfl rfl hel1 hperm hi
      (hin (cond_of hc hC1)) h191 h192 hv (.inr ⟨hE, h3⟩)))
  · obtain ⟨hC1, hC2⟩ := hasC_two hC
    have h3 := cond_of hc hC2
    rw [hend, decide_eq_true_eq] at h3
    exact .done _ (.inl (insFinish h hS8 cO_rs cO_dirty rfl cO_alookup cO_dirtyIn hA hb
        (fun _ hx => hx.1) hm hl hpc rfl rfl hel1 hperm hi
      (hin (cond_of hc hC1)) h191 h192 hv (.inl ⟨hE, h3⟩)))
  · have hlt : (L.getD i default).2.2 < (L.getD (i - 1) default).2.2 := by
      have := cond_of hc hC
      rw [hge] at this
      simpa using this
    obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := eI) rfl hl hE (by decide)
    rw [hst] at hpc
    have hgv := σIs_gOf hσ env
    have he := g_low 190 (env := env) hσ rfl
    set g' := gOf (σB eI lf.S) env with hg'
    have h166 : g' 166 = g 166 := he 166 (by omega)
    have h193 : g' 193 = BitVec.ofNat 64 (24 * i) := (hgv 193).trans h191
    have h195 : g' 195 = g 166 + BitVec.ofNat 64 (24 * (i - 1)) := by
      refine (hgv 195).trans ?_
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 166) (g 191)) (BitVec.ofNat 64 24) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h191, off_back _ (by omega), show 24 * i - 24 = 24 * (i - 1) by omega]
    have h2' : TwoAt g' 195 (i - 1) := ⟨by rw [h166]; exact h195,
        by rw [show g' 167 = g 167 from he 167 (by omega)]; omega⟩
    have hN : ∀ {s : Sym} {x : Nat}, s.eval env = BitVec.ofNat 64 x → x < 2 ^ 64 →
        (s.eval env).toNat = x := fun h1 h2 => by
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    refine .done _ (.inr ⟨g', insEdge (e := eI) (r := 195) (p := i - 1) (ax := [(at9 (.var 193), rD + 2, 24)])
      (X' := XI σs m0 a i i L (L.getD i default)) h hS8 cO_rs cO_dirty rfl cO_alookup cO_dirtyIn cI_rs rfl rfl
          ins_born.2.1 hA hb (fun _ hx => hx.1)
      hm hpc (fun q hq => by rw [List.mem_singleton.mp hq]; show 93 ≤ 195; decide) hpB hok hcov hg'.symm
          (fun j hj => he j (by omega)) h2' ?_
      fun σ' hS' _ => ⟨⟨hS', ?_, hperm, hi1, hi, Nat.le_refl i, hs, fun r h1 h2 => absurd h1 (by omega),
          (hgv 191).trans h191, ?_, ?_,
        ?_, ?_, ?_⟩, hi1, hlt, h2', h193⟩⟩)
    · intro q hq
      rw [List.mem_singleton.mp hq]
      show BinOp.apply .add .W64 (g' 166) (g' 193) = (eI.B.envAt k g' st1.data).base (rD + 2) + BitVec.ofInt 64 24
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [two_base (A := eI.B) cI_rs, h195, h193, h166, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
        show 24 * (i - 1) + 24 = 24 * i by omega]
    · rw [h166, hself]
      exact hel1
    · rw [h166]
      exact (hgv 192).trans h192
    · rw [h166]
      refine (hgv 196).trans ?_
      show env.base (rD + 2) + BitVec.ofInt 64 24 = _
      rw [hbase, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
          show 24 * (i - 1) + 24 = 24 * i by omega]
    · rw [hgv 198]
      exact hN hW1.1 hW1.2.2.2.1
    · rw [hgv 199]
      exact hN hW1.2.1 hW1.2.2.2.2.1
    · rw [hgv 194]
      exact hN hW1.2.2.1 hW1.2.2.2.2.2

/-- **The inner loop's head**: the pair below the hole one place up. -/
theorem cI_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {i t : Nat} {L : List Tri}
    {y : Tri} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 cI (XI σs m0 a i t L y) g st) :
    Eventually (step1 Host.exe) (fun st2 => (t = 1 ∧ ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1418
        (X1418 σs m0 a i L (L.getD 0 default)) g st2) ∨
      (2 ≤ t ∧ ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 cI2 (XI2 σs m0 a i t L (L.getD (t - 1) default)) g
          st2)) st := by
  refine walkStepB hp hA wIG_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  obtain ⟨-, -, σ, -, -, ⟨hS, hel, hperm, hi1, hi, hti, hs, hhi, h191, h192, h196, h198, h199, h194⟩, ht1, hlt, h2,
      h193⟩ := id hA.p
  have hlen : L.length = (placedCols a.layout.placements).length := by rw [hperm.length_eq, List.length_map]
  have hcap := hS.2.2.2.1
  have hcap2 := hS.2.2.2.2.2.1
  have hhl := holeAt_length (y := y) hti hi
  set env := cI.envAt k g st.data with henv
  have hreg : env.regions[rD + 2]? = some (g 195, 48) := two_region cI_rs g st.data k
  have hbase : env.base (rD + 2) = g 166 + BitVec.ofNat 64 (24 * (t - 1)) := (two_base cI_rs g st.data k).trans h2.1
  have hW0 := triW_of (env := env) (c := t - 1) (o := 0) hbase hel (by omega) rfl
  rw [holeAt_get_lt (by omega) hti hi] at hW0
  have hN : ∀ {s : Sym} {x : Nat}, s.eval env = BitVec.ofNat 64 x → x < 2 ^ 64 →
      (s.eval env).toNat = x := fun h1 h2 => by
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  have hb : ∀ σ, XI σs m0 a i t L y g σ st.data → BlksB σs m0 env [(rD + 2, 0, 48)] g σ st.data := fun σ hx =>
    (hx.1.1.two (k := k) cI_rs hx.2.2.2.1).1
  have h1e : insAt1.eval env = decide (t = 1) := by
    simp only [insAt1, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [show env.vars 193 = g 193 from rfl, h193, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
        ofNat_inj (by omega) (by omega)]
    omega
  unfold fI at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨⟨hn, hwr⟩, hf⟩ := hf
  have hwT := triple_wr (x := L.getD (t - 1) default) (c := t) hm hwr hreg (by omega) (hN hW0.1 hW0.2.2.2.1)
      (hN hW0.2.1 hW0.2.2.2.2.1)
    (hN hW0.2.2.1 hW0.2.2.2.2.2) h2.1 (by omega)
  have hw : writesWithin lf.S (limS2 cI) = true := by
    rcases hf with ⟨hE, -⟩ | ⟨hE, -⟩
    · exact edge_writes (e := { B := c1418 }) rfl hl hE (by decide)
    · exact edge_writes rfl hl hE (by decide)
  have hel1 := ins_set h hS8 hA cI_rs cI_dirty hS h2 hm hw hn (.inr ⟨by omega, rfl⟩) hel (by omega) hwT
  rw [holeAt_set hti hi, holeAt_shift ht1 hti hi] at hel1
  have hhi' : ∀ r, t - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2 := fun r h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact hlt
    · exact hhi r (by omega) h2
  rcases hf with ⟨hE, hC⟩ | ⟨hE, hC⟩
  · have h1 := cond_of hc hC
    rw [h1e, decide_eq_true_eq] at h1
    subst h1
    obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := { B := c1418 }) rfl hl hE (by decide)
    rw [hst] at hpc
    have hg' : gOf (σB { B := c1418 } lf.S) env = g := σIs_nil hσ env
    refine .done _ (.inl ⟨rfl, g, insEdge (e := { B := c1418 }) (r := 166) (p := 0) (ax := [(.var 166, rD + 2, 0), (at9
        (.var 193), rD + 2, 24)])
      (X' := X1418 σs m0 a i L (L.getD 0 default)) h hS8 cI_rs cI_dirty rfl cI_alookup cI_dirtyIn c1418_rs rfl rfl
          ins_born.2.2.2 hA hb
      (fun _ hx => hx.1.1) hm hpc (fun _ h => absurd h List.not_mem_nil) hpB hok hcov hg' (fun _ _ => rfl) ⟨by simp,
          by omega⟩ ?_
      fun σ' hS' _ => ⟨⟨hS', hel1, hperm, hi1, hi, Nat.zero_le _, hs, hhi', h191, h192, h196, h198, h199, h194⟩, h193⟩⟩)
    have hb1 := two_base c1418_rs g st1.data k
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g 166 = (c1418.envAt k g st1.data).base (rD + 2) + BitVec.ofInt 64 0
      rw [hb1]
      simp
    · show BinOp.apply .add .W64 (g 166) (g 193) = (c1418.envAt k g st1.data).base (rD + 2) + BitVec.ofInt 64 24
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hb1, h193]
      rfl
  · have h1 := cond_of hc hC
    rw [h1e, decide_eq_false_iff_not] at h1
    let e : EdgeB := { B := cI2, extra := fun S => [(197, .bin .sub .W64 (.bin .add .W64 (rg S .r9) (rg S .rdi))
        (.lit 48))] }
    obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := e) rfl hl hE (by decide)
    rw [hst] at hpc
    have hgv := σIs_gOf hσ env
    have he := g_low 190 (env := env) hσ rfl
    set g' := gOf (σB e lf.S) env with hg'
    have h166 : g' 166 = g 166 := he 166 (by omega)
    have h193' : g' 193 = BitVec.ofNat 64 (24 * t) := (hgv 193).trans h193
    have h197 : g' 197 = g 166 + BitVec.ofNat 64 (24 * (t - 2)) := by
      refine (hgv 197).trans ?_
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 166) (g 193)) (BitVec.ofNat 64 48) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h193, off_back _ (by omega), show 24 * t - 48 = 24 * (t - 2) by omega]
    have h2' : TwoAt g' 197 (t - 2) := ⟨by rw [h166]; exact h197,
        by rw [show g' 167 = g 167 from he 167 (by omega)]; omega⟩
    refine .done _ (.inr ⟨by omega, g', insEdge (e := e) (r := 197) (p := t - 2)
      (ax := [(at9 (.var 193), rD + 2, 48), (at9 (.bin .add .W64 (.var 193) (.lit (2 ^ 64 - 24))), rD + 2, 24)])
      (X' := XI2 σs m0 a i t L (L.getD (t - 1) default)) h hS8 cI_rs cI_dirty rfl cI_alookup cI_dirtyIn cI2_rs rfl rfl
          ins_born.2.2.1 hA hb
      (fun _ hx => hx.1.1) hm hpc (fun q hq => by rw [List.mem_singleton.mp hq]; show 93 ≤ 197; decide) hpB hok hcov
          hg'.symm
      (fun j hj => he j (by omega)) h2' ?_
      fun σ' hS' _ => ⟨⟨hS', by rw [h166]; exact hel1, hperm, hi1, hi, by omega, hs, hhi', (hgv 191).trans h191,
          by rw [h166]; exact (hgv 192).trans h192,
        by rw [h166]; exact (hgv 196).trans h196, by rw [hgv 198]; exact h198, by rw [hgv 199]; exact h199,
            by rw [hgv 194]; exact h194⟩,
        by omega, h2', h193'⟩⟩)
    have hb1 := two_base (A := e.B) cI2_rs g' st1.data k
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (g' 166) (g' 193) = (e.B.envAt k g' st1.data).base (rD + 2) + BitVec.ofInt 64 48
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hb1, h197, h193', h166, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, addr_add,
          show 24 * (t - 2) + 48 = 24 * t by omega]
    · show BinOp.apply .add .W64 (g' 166) (BinOp.apply .add .W64 (g' 193) (BitVec.ofNat 64 (2 ^ 64 - 24))) =
        (e.B.envAt k g' st1.data).base (rD + 2) + BitVec.ofInt 64 24
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hb1, h197, h193', h166, ofNat_back (by omega) (by decide),
          show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
        show 24 * (t - 2) + 24 = 24 * t - 24 by omega]

/-- Past pair `i`, the pairs' end. -/
theorem insEnd_eval {A : Cut2} {i n : Nat} (h196 : g 196 = g 166 + BitVec.ofNat 64 (24 * i))
    (h192 : g 192 = g 166 + BitVec.ofNat 64 (24 * n))
    (hi : 24 * i + 24 < 2 ^ 64) (hn : 24 * n < 2 ^ 64) : insEndI.eval (A.envAt k g st.data) = decide (i + 1 = n) ∧
      (Sym.bin .sub .W64 (.bin .add .W64 (.var 196) (.lit 24)) (.lit 24)).eval
          (A.envAt k g st.data) = g 166 + BitVec.ofNat 64 (24 * i) := by
  constructor
  · simp only [insEndI, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [show (A.envAt k g st.data).vars 196 = g 196 from rfl, show (A.envAt k g st.data).vars 192 = g 192 from rfl,
        h196, h192, addr_add,
      Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.add_right_inj, ofNat_inj hi hn]
    omega
  · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 196) (BitVec.ofNat 64 24)) (BitVec.ofNat 64 24) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_sub_cancel, h196]

/-- **At `cI2`**: the hole one place down more, or pair `i` in it. -/
theorem cI2_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {i t : Nat} {L : List Tri}
    {y : Tri} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 cI2 (XI2 σs m0 a i t L y) g st) :
    Eventually (step1 Host.exe) (fun st2 => InsNext cold rt S σs T pool wp cell sc a k tb m0 i st2 ∨
      ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 cI (XI σs m0 a i (t - 1) L y) g st2) st := by
  refine walkStepB hp hA wI2G_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  obtain ⟨-, -, σ, -, -, ⟨hS, hel, hperm, hi1, hi, hti, hs, hhi, h191, h192, h196, h198, h199, h194⟩, ht2, h2,
      h193⟩ := id hA.p
  have hlen : L.length = (placedCols a.layout.placements).length := by rw [hperm.length_eq, List.length_map]
  have hcap := hS.2.2.2.1
  have hcap2 := hS.2.2.2.2.2.1
  have hhl := holeAt_length (y := y) hti hi
  set env := cI2.envAt k g st.data with henv
  have hreg : env.regions[rD + 2]? = some (g 197, 48) := two_region cI2_rs g st.data k
  have hbase : env.base (rD + 2) = g 166 + BitVec.ofNat 64 (24 * (t - 2)) := (two_base cI2_rs g st.data k).trans h2.1
  have hW0 := triW_of (env := env) (c := t - 2) (o := 0) hbase hel (by omega) rfl
  rw [holeAt_get_lt (by omega) hti hi] at hW0
  have hb : ∀ σ, XI2 σs m0 a i t L y g σ st.data → BlksB σs m0 env [(rD + 2, 0, 48)] g σ st.data := fun σ hx =>
    (hx.1.1.two (k := k) cI2_rs hx.2.2.1).1
  have hlt : insLtC.eval env = decide ((L.getD i default).2.2 < (L.getD (t - 2) default).2.2) := by
    simp only [insLtC, SBool.eval, CmpOp.apply, low_W64]
    rw [show (Sym.load (rD + 2) 16 8).eval env = _ from hW0.2.2.1, show (Sym.var 194).eval env = g 194 from rfl,
      show g 194 = BitVec.ofNat 64 (L.getD i default).2.2 by rw [← h194, BitVec.ofNat_toNat, BitVec.setWidth_eq],
      ult_ofNat (by rw [← h194]; exact (g 194).isLt) hW0.2.2.2.2.2]
  unfold fI2 at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  rcases hf with ⟨⟨hn, hE⟩, hC⟩ | ⟨⟨hn, hwr⟩, hf⟩
  · have h3 := cond_of hc hC
    rw [hlt, decide_eq_true_eq] at h3
    obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := eI) rfl hl hE (by decide)
    rw [hst] at hpc
    have hel1 := ins_keep h hS8 hA cI2_rs cI2_dirty hS h2 hm (writes_of_edgeOk2 hok) hn hel (by omega)
    have hgv := σIs_gOf hσ env
    have he := g_low 190 (env := env) hσ rfl
    set g' := gOf (σB eI lf.S) env with hg'
    have h166 : g' 166 = g 166 := he 166 (by omega)
    have hs24 : g 193 + BitVec.ofNat 64 18446744073709551592 = BitVec.ofNat 64 (24 * (t - 1)) := by
      rw [h193, show (18446744073709551592 : Nat) = 2 ^ 64 - 24 from rfl, ofNat_back (by omega) (by decide),
          show 24 * t - 24 = 24 * (t - 1) by omega]
    have h193' : g' 193 = BitVec.ofNat 64 (24 * (t - 1)) := by
      refine (hgv 193).trans ?_
      show BinOp.apply .add .W64 (g 193) (BitVec.ofNat 64 18446744073709551592) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hs24
    have h195 : g' 195 = g 166 + BitVec.ofNat 64 (24 * (t - 1 - 1)) := by
      refine (hgv 195).trans ?_
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 166) (BinOp.apply .add .W64 (g 193)
          (BitVec.ofNat 64 18446744073709551592)))
        (BitVec.ofNat 64 24) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hs24, off_back _ (by omega), show 24 * (t - 1) - 24 = 24 * (t - 1 - 1) by omega]
    have h2' : TwoAt g' 195 (t - 1 - 1) := ⟨by rw [h166]; exact h195,
        by rw [show g' 167 = g 167 from he 167 (by omega)]; omega⟩
    refine .done _ (.inr ⟨g', insEdge (e := eI) (r := 195) (p := t - 1 - 1) (ax := [(at9 (.var 193), rD + 2, 24)])
      (X' := XI σs m0 a i (t - 1) L y) h hS8 cI2_rs cI2_dirty rfl cI2_alookup cI2_dirtyIn cI_rs rfl rfl ins_born.2.1 hA
          hb (fun _ hx => hx.1.1)
      hm hpc (fun q hq => by rw [List.mem_singleton.mp hq]; show 93 ≤ 195; decide) hpB hok hcov hg'.symm
          (fun j hj => he j (by omega)) h2' ?_
      fun σ' hS' _ => ⟨⟨hS', by rw [h166]; exact hel1, hperm, hi1, hi, hti, hs, hhi, (hgv 191).trans h191,
          by rw [h166]; exact (hgv 192).trans h192,
        by rw [h166]; exact (hgv 196).trans h196, by rw [hgv 198]; exact h198, by rw [hgv 199]; exact h199,
            by rw [hgv 194]; exact h194⟩,
        by omega, by rw [show t - 1 - 1 = t - 2 by omega]; exact h3, h2', h193'⟩⟩)
    intro q hq
    rw [List.mem_singleton.mp hq]
    show BinOp.apply .add .W64 (g' 166) (g' 193) = (eI.B.envAt k g' st1.data).base (rD + 2) + BitVec.ofInt 64 24
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [two_base (A := eI.B) cI_rs, h195, h193', h166, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
      show 24 * (t - 1 - 1) + 24 = 24 * (t - 1) by omega]
  · have hw : writesWithin lf.S (limS2 cI2) = true := by
      rcases hf with ⟨hE, -⟩ | ⟨hE, -⟩
      · exact edge_writes (e := e907) rfl hl hE (by decide)
      · exact edge_writes (e := eO) rfl hl hE (by decide)
    have hwT := triple_wr (x := L.getD i default) (c := t - 1) hm hwr hreg (by omega) h198 h199 h194 h2.1 (by omega)
    have hel1 := ins_set h hS8 hA cI2_rs cI2_dirty hS h2 hm hw hn (.inr ⟨by omega, rfl⟩) hel (by omega) hwT
    rw [holeAt_set hti hi] at hel1
    have hle : (L.getD (t - 1 - 1) default).2.2 ≤ (L.getD i default).2.2 := by
      have h3 : insLtC.eval env = false := by
        rcases hf with ⟨-, hC⟩ | ⟨-, hC⟩ <;> exact cond_of hc (hasC_two hC).2
      rw [hlt, decide_eq_false_iff_not] at h3
      rw [show t - 1 - 1 = t - 2 by omega]
      omega
    obtain ⟨hp', hl', hs'⟩ := ins_done hperm hi hti hs (fun _ => hle) hhi
    obtain ⟨hE1, hE2⟩ := insEnd_eval (k := k) (A := cI2) (st := st) h196 h192 (by omega) (by omega)
    refine .done _ (.inl (insFinish h hS8 cI2_rs cI2_dirty rfl cI2_alookup cI2_dirtyIn hA hb
        (fun _ hx => hx.1.1) hm hl hpc rfl rfl hel1 hp'
      (by rw [hl']; exact hi) hs' h191 (by rw [hl']; exact h192) hE2 ?_))
    rw [hl']
    rcases hf with ⟨hE, hC⟩ | ⟨hE, hC⟩
    · have h3 := cond_of hc (hasC_two hC).1
      rw [hE1, decide_eq_true_eq] at h3
      exact .inl ⟨hE, h3⟩
    · have h3 := cond_of hc (hasC_two hC).1
      rw [hE1, decide_eq_false_iff_not] at h3
      exact .inr ⟨hE, h3⟩

/-- **At `c1418`**: pair `i` first. -/
theorem c1418_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {i : Nat} {L : List Tri}
    {y : Tri} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c1418 (X1418 σs m0 a i L y) g st) :
    Eventually (step1 Host.exe) (InsNext cold rt S σs T pool wp cell sc a k tb m0 i) st := by
  refine walkStepB hp hA w1418G_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  obtain ⟨-, -, σ, -, -, ⟨hS, hel, hperm, hi1, hi, hti, hs, hhi, h191, h192, h196, h198, h199, h194⟩, h193⟩ := id hA.p
  have hlen : L.length = (placedCols a.layout.placements).length := by rw [hperm.length_eq, List.length_map]
  have hcap := hS.2.2.2.1
  have hcap2 := hS.2.2.2.2.2.1
  have hhl := holeAt_length (y := y) hti hi
  have h2 : ∀ {σ}, X1418 σs m0 a i L y g σ st.data → TwoAt g 166 0 := fun _ => ⟨by simp, by omega⟩
  have hb : ∀ σ, X1418 σs m0 a i L y g σ st.data → BlksB σs m0 (c1418.envAt k g st.data) [(rD + 2, 0,
      48)] g σ st.data := fun σ hx =>
    (hx.1.1.two (k := k) c1418_rs (h2 hx)).1
  have h20 : TwoAt g 166 0 := ⟨by simp, by omega⟩
  unfold f1418 at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨⟨hn, hwr⟩, hf⟩ := hf
  have hw : writesWithin lf.S (limS2 c1418) = true := by
    rcases hf with ⟨hE, -⟩ | ⟨hE, -⟩
    · exact edge_writes (e := e907) rfl hl hE (by decide)
    · exact edge_writes (e := eO) rfl hl hE (by decide)
  have hwT := triple_wr (x := L.getD i default) (c := 0) hm hwr (two_region c1418_rs g st.data k)
      (by omega) h198 h199 h194 h20.1 rfl
  have hel1 := ins_set h hS8 hA c1418_rs c1418_dirty hS h20 hm hw hn (.inl ⟨rfl, rfl⟩) hel (by omega) hwT
  rw [holeAt_set hti hi] at hel1
  obtain ⟨hp', hl', hs'⟩ := ins_done hperm hi hti hs (fun h0 => absurd h0 (Nat.lt_irrefl 0)) hhi
  obtain ⟨hE1, hE2⟩ := insEnd_eval (k := k) (A := c1418) (st := st) h196 h192 (by omega) (by omega)
  refine .done _ (insFinish h hS8 c1418_rs c1418_dirty rfl c1418_alookup c1418_dirtyIn hA hb
      (fun _ hx => hx.1.1) hm hl hpc rfl rfl hel1 hp'
    (by rw [hl']; exact hi) hs' h191 (by rw [hl']; exact h192) hE2 ?_)
  rw [hl']
  rcases hf with ⟨hE, hC⟩ | ⟨hE, hC⟩
  · have h3 := cond_of hc hC
    rw [hE1, decide_eq_true_eq] at h3
    exact .inl ⟨hE, h3⟩
  · have h3 := cond_of hc hC
    rw [hE1, decide_eq_false_iff_not] at h3
    exact .inr ⟨hE, h3⟩

/-! ## The runs -/

/-- **The inner loop**: to the next pair or the join. -/
theorem ins_inner (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {i : Nat} {L : List Tri} :
    ∀ t {y : Tri} {g : Nat → BitVec 64} {st : MachineState}, AtQ cold rt S σs T pool wp cell sc a k tb m0 cI
        (XI σs m0 a i t L y) g st →
      Eventually (step1 Host.exe) (InsNext cold rt S σs T pool wp cell sc a k tb m0 i) st := by
  intro t
  induction t with
  | zero =>
    intro y g st hA
    obtain ⟨-, -, σ, -, -, -, h1, -⟩ := id hA.p
    exact absurd h1 (by decide)
  | succ t ih =>
    intro y g st hA
    refine (cI_step hp h hS8 hA).bind fun st1 h1 => ?_
    rcases h1 with ⟨-, _, h1⟩ | ⟨-, _, h1⟩
    · exact c1418_step hp h hS8 h1
    · exact (cI2_step hp h hS8 h1).bind fun st2 h2 => h2.elim (.done _) fun ⟨_, h2⟩ => ih h2

/-- **The insertion sort** from the outer loop's head: to the join. -/
theorem ins_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    :
    ∀ n i, i + n = (placedCols a.layout.placements).length → ∀ {L : List Tri} {g : Nat → BitVec 64} {st : MachineState},
      AtQ cold rt S σs T pool wp cell sc a k tb m0 cO (XO σs m0 a i L) g st →
      Eventually (step1 Host.exe) (fun st2 => ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g
          st2) st := by
  intro n
  induction n with
  | zero =>
    intro i hi L g st hA
    obtain ⟨-, -, σ, -, -, -, -, hperm, -, h1, -⟩ := id hA.p
    rw [hperm.length_eq, List.length_map] at h1
    omega
  | succ n ih =>
    intro i hi L g st hA
    have next : ∀ st2, InsNext cold rt S σs T pool wp cell sc a k tb m0 i st2 →
        Eventually (step1 Host.exe) (fun st2 => ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g
            st2) st2 := fun st2 h2 =>
      h2.elim (fun ⟨_, _, h2⟩ => ih (i + 1) (by omega) h2) fun h => .done _ h
    exact (cO_step hp h hS8 hA).bind fun st1 h1 => h1.elim (next st1) fun ⟨_, h1⟩ => (ins_inner hp h hS8 i h1).bind next

/-- **The sort** (`cSort`): `ipnsort` from `21` pairs on, else the insertion sort; to the join, or a stop. -/
theorem sort_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S)
    (hsort : SortS Stp rt Sr) (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 cSort (XSort σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g
        st2) ∨
        Stp st2) st := by
  refine walkStepB hp hA wSortG_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  unfold fSort at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ⟨⟨⟨⟨⟨hE, hrdi⟩, hrsi⟩, hC⟩, hσ⟩, hpB⟩ | ⟨hE, -⟩
  · unfold callI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨hs, hrsp⟩ := hE
    rcases leafOkB_cases hl with ⟨i, hs', -⟩ | ⟨i, e, hs', -⟩ | ⟨l, e, hs', he, hle, hok, hcov⟩
    · rw [hs] at hs'
      cases hs'
    · rw [hs] at hs'
      cases hs'
    · have hl' : l = ProverAsm.Contract.Sort.ipnsortLabel := by
        rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
        rfl
      subst hl'
      rw [show cSort.ret = 7873 from rfl] at he
      have he' : e = { B := c7873, call := some ProverAsm.Contract.Sort.ipnsortLabel } := by
        simp only [tgtSort, Option.some.injEq] at he
        exact he.symm
      subst he'
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB hpc
      simp only [tgtSort, Option.map_some, Option.getD_some] at hσ hpB
      exact (cSort_ipn (Stp := Stp) h hS8 hSr hsort hA hm hc hpc (by simpa using hrsp) hC hrdi hrsi hσ hpB hok
          hcov).bind fun st2 h2 =>
        h2.elim (fun ⟨_, h2⟩ => (c7873_step hp h hS8 w7873G_ok h2).mono fun _ h => .inl h) fun h2 => .done _ (.inr h2)
  · obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := eO) rfl hl hE (by decide)
    rw [hst] at hpc
    obtain ⟨⟨hB, -⟩, -, σ, -, -, hx829, h171, h168, hle, h2, hpb⟩ := id hA.p
    set env := cSort.envAt k g st.data
    have hgv := σIs_gOf hσ env
    have he := g_low 190 (env := env) hσ rfl
    have h166 := he 166 (by omega)
    have hlen : (trisOf a).length = (placedCols a.layout.placements).length := List.length_map ..
    have h190 : gOf (σB eO lf.S) env 190 = g 166 + BitVec.ofNat 64 (24 * 0) := by
      refine (hgv 190).trans ?_
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 166) (BitVec.ofNat 64 24)) (BitVec.ofNat 64 24) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_sub_cancel]
      simp
    have h192 : gOf (σB eO lf.S) env 192 = g 166 + BitVec.ofNat 64 (24 * (trisOf a).length) := by
      refine (hgv 192).trans ?_
      show BinOp.apply .add .W64 (g 166) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 168)
        (BinOp.apply .mul .W64 (g 168) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [show g 168 = BitVec.ofNat 64 (trisOf a).length by rw [hlen, ← h168, BitVec.ofNat_toNat, BitVec.setWidth_eq],
          sortEnd_eval]
    have h2' : TwoAt (gOf (σB eO lf.S) env) 190 (1 - 1) := ⟨by rw [h166]; exact h190,
        by rw [he 167 (by omega)]; show 0 + 2 ≤ (g 167).toNat; omega⟩
    have hel := pairsB_walk h hS8 hA cSort_rs cSort_dirty hB.2.2.2.1 hx829 hpb hle (fun _ ⟨_, ht,
        _⟩ => absurd ht List.not_mem_nil) hm
      (writes_of_edgeOk2 hok)
    refine (ins_run hp h hS8 ((placedCols a.layout.placements).length - 1) 1 (by omega) (L := trisOf a) (insEdge
        (e := eO) (r := 190) (p := 1 - 1)
      (ax := []) (X' := XO σs m0 a 1 (trisOf a)) h hS8 cSort_rs cSort_dirty rfl cSort_alookup cSort_dirtyIn cO_rs rfl
          rfl ins_born.1 hA
      (fun σ hx => X829.blks hx.1) (fun σ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.2.1,
          hx.2.2.2.2.2.2.2⟩) hm hpc
      (fun q hq => by rw [List.mem_singleton.mp hq]; show 93 ≤ 190; decide) hpB hok hcov rfl (fun j hj => he j
          (by omega)) h2'
      (fun _ h => absurd h List.not_mem_nil) fun σ' hS' _ => ⟨hS', ?_, List.Perm.refl _, Nat.le_refl 1, by omega,
          pairwise_take_one _, h2',
        (hgv 191).trans rfl, by rw [h166]; exact h192⟩)).mono fun _ h => .inl h
    rw [h166]
    exact hel

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.sort_run
