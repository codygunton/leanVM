module

public import ProverAsm.Layout.X64.Build.S2BPlaceK

/-!
# `split_stack` (S2), its placement loop: the facts and the windows' last turn

At the placement loop's head (`cL2`) at pair `t` of `placedOrder` (`XL2 t`) the join's facts hold, the pair at ghost
176, the pairs' end at 177, and the windows in memory `carve`'s on the first `t` pairs (`CarveAt`). At the
placements' end (`c1038`, `XEnd`) the pairs are freed and the windows `carve`'s on all of them.

- `CarveAt`, `XL2`, `XEnd`, `Blks.sub`, `Blks.keep'`, `X919.congr`, `X907.pairsB`, `ne_of_apart`;
- `sortEnd_eval`: the pairs' end; `edge_parts`: a leaf's edge;
- `hregLo`: a region of a cut of the windows below `rD + 3`, the start's bytes or one of the `Vec`s' buffers;
- `cWinV12_cL2`: the windows' last turn on to the placement loop, with pairs;
- `cWinV12_end`: the windows' last turn on to `c1038`, with no pairs and no pairs' block.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Win Buf carve placedOrder)
open LeanVM.Protocol.Verifier (Placement)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **`carve`'s state after the first `t` pairs** in the ghosts and the memory: the count placed (178), `q`'s
cursor (179) and rest (180), the windows at ghost 173. -/
def CarveAt (a : BuildArgs) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ wins placed, carve (g 94).toNat ((placedOrder a.layout.placements).take t) initW 0 = some (wins, placed) ∧
    g 178 = BitVec.ofNat 64 placed ∧ g 179 = g 95 + BitVec.ofNat 64 (8 * placed) ∧
    g 180 = BitVec.ofNat 64 ((g 94).toNat - placed) ∧ WinsAt d.dmem (g 173) (baQ (g 95)) wins

/-- **At the placement loop's head** (`cL2`) at pair `t`: `X919`'s, the pair at ghost 176, the pairs' end at 177,
`carve`'s state after the first `t` pairs. -/
def XL2 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (t : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  X919 σs T sc m0 a g σ d ∧ t < (placedOrder a.layout.placements).length ∧
    g 176 = g 166 + BitVec.ofNat 64 (24 * t) ∧
    g 177 = g 166 + BitVec.ofNat 64 (24 * (placedOrder a.layout.placements).length) ∧ CarveAt a t g d

/-- **At the placements' end** (`c1038`): the allocations' blocks and the windows, `carve`'s windows on all the pairs,
`q`'s rest at ghosts 182 and 183. -/
def XEnd (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  X829 σs T sc m0 a g σ d ∧ Blks σs T sc m0 (LU a g 27 ++ [(g 173, 3360)]) σ d ∧
    (g 26 = 0 ∨ (g 173, 3360) ≠ (g 22, 8 * (g 26).toNat)) ∧
    ∃ wins placed, carve (g 94).toNat (placedOrder a.layout.placements) initW 0 = some (wins, placed) ∧
      g 182 = g 95 + BitVec.ofNat 64 (8 * placed) ∧ g 183 = BitVec.ofNat 64 ((g 94).toNat - placed) ∧
      WinsAt d.dmem (g 173) (baQ (g 95)) wins

/-- `Blks` of a sublist. -/
theorem Blks.sub {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {L L' : List (BitVec 64 × Nat)}
    {σ : RtState} {d : MachineData} (hb : Blks σs T sc m0 L σ d) (hs : L'.Sublist L) : Blks σs T sc m0 L' σ d :=
  ⟨fun x hx hp => hb.1 x (hs.subset hx) hp, hb.2.sublist hs⟩

/-- `X919` reads no ghost from 174 on. -/
theorem X919.congr {σs : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BuildArgs}
    {g g' : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hx : X919 σs T sc m0 a g σ d)
    (he : ∀ j < 174, g' j = g j) : X919 σs T sc m0 a g' σ d := by
  obtain ⟨hx907, hbl, hg22⟩ := hx
  have hPL : blksPairs a g' = blksPairs a g := by
    unfold blksPairs
    rw [LU_congr_lt fun i hi => he i (by omega), he 166 (by omega), he 167 (by omega)]
  refine ⟨hx907.congr fun j hj => he j (by omega), ?_, ?_⟩
  · rw [hPL, he 173 (by omega)]
    exact hbl
  · rw [he 173 (by omega), he 22 (by omega), he 26 (by omega)]
    exact hg22

end

/-- **The pairs' end** as the loop computes it, `x + 2 x` words of `8` bytes: `24 x`. -/
theorem sortEnd_eval {b : BitVec 64} {n : Nat} :
    BinOp.apply .add .W64 b (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      b + BitVec.ofNat 64 (24 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 24 * n = (n + n * 2) * 8 by omega, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_mul]

/-- **A walk to one edge** (`edgeTo A tgt lf i l n`, `tgt i` the edge `e`): its parts. -/
theorem edge_parts {A : Cut2} {tgt : Nat → Option EdgeB} {lf : Leaf} {i : Nat} {e : EdgeB} {l : List (Nat × Sym)}
    {n : Nat} (htgt : tgt i = some e) (hl : leafOkB A tgt (limS2 A) lf = true)
    (hE : edgeTo A tgt lf i l n = true) (hst : stopSites.contains i = false) :
    lf.stop = .at i ∧ σIs (σB e lf.S) l = true ∧ pB (σB e lf.S) [] A e.B = n ∧
      edgeOk2 (σB e lf.S) A e.B (pB (σB e lf.S) [] A e.B) lf.S (limS2 A) = true ∧
      (covL A (pB (σB e lf.S) [] A e.B) A.dirty).all (covered (σB e lf.S) [] A e.B) = true := by
  unfold edgeTo atI at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
  unfold σAt at hσ
  unfold pAt at hpB
  rw [hs] at hσ hpB
  simp only [htgt, Option.map_some, Option.getD_some] at hσ hpB
  rcases leafOkB_cases hl with ⟨i', hs', hi, -⟩ | ⟨i', e', hs', hi, he, hok, hcov⟩ | ⟨l', e', hs', -⟩
  · rw [hs] at hs'
    cases hs'
    rw [hst] at hi
    cases hi
  · rw [hs] at hs'
    cases hs'
    rw [htgt] at he
    cases he
    exact ⟨hs, hσ, hpB, hok, hcov⟩
  · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- **A region of a cut of the windows below `rD + 3`**, `g'` the source's below `166` with `.LCPI325_1` at 165:
the start's bytes, or one of the `Vec`s' buffers, apart from a block `y` apart from those. -/
theorem hregLo (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) {xs : List (Nat × Nat)} (hAr : A.rs = rsB xs) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {B : Cut2} {ys : List (Nat × Nat)}
    (hBr : B.rs = rsB ((165, 16) :: ys)) {g' : Nat → BitVec 64} (he : ∀ j < 165, g' j = g j)
    (h165 : g' 165 = addrOf ".LCPI325_1") {y : BitVec 64 × Nat}
    (h98 : ∀ q, InRange y.1 y.2 q → ¬ InRange (g 98) 864 q) (h99 : ∀ q, InRange y.1 y.2 q → ¬ InRange (g 99) 648 q) :
    ∀ r2 b2 n2, r2 < rD + 3 → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome ∧
        ∀ z ∈ sc.blocks T, ¬ InRange z.1 z.2 (b2 + BitVec.ofNat 64 j)) ∨
      (0 < n2 ∧ ∀ q, InRange y.1 y.2 q → ¬ InRange b2 n2 q) := by
  intro r2 b2 n2 hr2 hb2
  have hb2' := hb2
  rw [Cut.regions_get, hBr] at hb2'
  rcases (show r2 < rD ∨ r2 = rD ∨ r2 = rD + 1 ∨ r2 = rD + 2 by omega) with hlt | rfl | rfl | rfl
  · refine .inl ⟨?_, fun j hj => ?_⟩
    · rw [rsB_lt _ (by omega), rsS2_lt _ _ hlt] at hb2'
      obtain ⟨q, hq, he'⟩ := Option.map_eq_some_iff.mp hb2'
      rw [← (Prod.mk.inj he').2]
      exact (rsD_ok q (List.mem_of_getElem? hq)).2
    · have hrb : (A.envAt k g st.data).regions[r2]? = some (b2, n2) := by
        show (A.regions g)[r2]? = _
        rw [Cut.regions_get, hAr, rsB_lt _ (by omega), rsS2_lt _ _ hlt]
        rw [rsB_lt _ (by omega), rsS2_lt _ _ hlt] at hb2'
        obtain ⟨q, hq, he'⟩ := Option.map_eq_some_iff.mp hb2'
        rw [hq, Option.map_some, ← he', he q.1 (by have := (rsD_ok q (List.mem_of_getElem? hq)).1; omega)]
      obtain ⟨h1, h2, -, h4⟩ := rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ xs)
        (by rw [hAr]; exact rsB_eq xs) hAl hg h83 h87 hlt hrb hj
      exact ⟨h1, h2, h4⟩
  · rw [show (rsB ((165, 16) :: ys))[rD]? = some (98, 864) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, he 98 (by omega)] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact .inr ⟨by decide, h98⟩
  · rw [show (rsB ((165, 16) :: ys))[rD + 1]? = some (99, 648) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, he 99 (by omega)] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    exact .inr ⟨by decide, h99⟩
  · rw [show (rsB ((165, 16) :: ys))[rD + 2]? = some (165, 16) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, h165] at hb2'
    obtain ⟨rfl, rfl⟩ := hb2'
    refine .inl ⟨by decide, fun j hj => ?_⟩
    obtain ⟨hs0, ho, hl, -⟩ := fixed_rod h ⟨_, List.mem_append_right _ lcpi1_rod, inR _ hj⟩
    exact ⟨ho, hs0, fun z hz hin => hl ⟨z, hz, hin⟩⟩

omit [Host] in
theorem cL2_rs : cL2.rs = rsB (rsWin ++ [(176, 24)]) := rfl
omit [Host] in
theorem cL2_bounds : cL2.bounds = boundsD ++ [] := rfl
omit [Host] in
theorem cL2_aliases : cL2.aliases = aliasD ++ [] := rfl
omit [Host] in
theorem cL2_dirty : cL2.dirty = dirtyS2 true true ++ [(rD + 3, 0, 3360), (rD + 4, 0, 24)] := rfl
omit [Host] in
theorem cL2_dirtyIn : dirtyIn cL2 = true := by decide +kernel
omit [Host] in
theorem cL2_alookup : cL2.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup []

/-- The pairs at the join (`X907`), at least one: in their block (`PairsB`), their count ghost 168. -/
theorem X907.pairsB {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hx : X907 σs T sc m0 a g σ d)
    (hne : g 168 ≠ 0) : PairsB σs T sc m0 a (placedOrder a.layout.placements) g σ d ∧
      g 168 = BitVec.ofNat 64 (placedOrder a.layout.placements).length ∧
      0 < (placedOrder a.layout.placements).length ∧
      (placedOrder a.layout.placements).length ≤ (g 167).toNat := by
  obtain ⟨-, -, hlen, hle, hp⟩ := hx
  have h168 : g 168 = BitVec.ofNat 64 (placedOrder a.layout.placements).length := by
    rw [← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpos : 0 < (placedOrder a.layout.placements).length := by
    rcases Nat.eq_zero_or_pos (placedOrder a.layout.placements).length with h0 | h0
    · rw [h0] at h168
      exact absurd h168 hne
    · exact h0
  refine ⟨hp.resolve_left ?_, h168, hpos, hle⟩
  rintro ⟨h0, -⟩
  rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle
  omega

/-- **The windows' last turn to the placement loop** (`cWinV 12` to `cL2`, pair `0`), with pairs: windows `192` to
`209` the empty slice, so all `210` `initW`; the first pair region `rD + 4`, inside the pairs' block. -/
theorem cWinV12_cL2 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st st1 : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 12) (XWin σs T sc m0 a 192) g st) {lf : Leaf}
    (hm : Match ((cWinV 12).envAt k g st.data) lf.S st1.data) (hc : CondsOk ((cWinV 12).envAt k g st.data) lf.conds)
    (hl : leafOkB (cWinV 12) (tgtWinV 12) (limS2 (cWinV 12)) lf = true)
    (hpc : Stop.Ok ((cWinV 12).envAt k g st.data) k st1 lf.stop)
    (hwin : winsIn lf.S 192 210 = true) (hnw : noW lf.S (rD + 3) 0 3072 = true)
    (hE : edgeTo (cWinV 12) (tgtWinV 12) lf 1004
      [(176, .var 166), (177, sortEndS), (179, .var 95), (180, .var 94), (178, .lit 0)] (rD + 4) = true)
    (hC : hasC lf.conds [(zeroC 168, false)] = true) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g, AtB (k := k) S σs T pool wp tb sc m0 R cL2 (XL2 σs T sc m0 a 0) g st2) st1 := by
  obtain ⟨hs, hσ, hpB, hok, hcov⟩ := edge_parts (e := { B := cL2 }) rfl hl hE (by decide)
  rw [hs] at hpc
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  set env := (cWinV 12).envAt k g st.data
  set e : EdgeB := { B := cL2 }
  set g' := gOf (σB e lf.S) env with hg'
  have hgv := σIs_gOf hσ env
  have hlow : ∀ j, j < 176 ∨ 180 < j → g' j = g j := fun j hj => by
    rw [hg', hgv]
    have h1 : (j == 176) = false := beq_false_of_ne (by omega)
    have h2 : (j == 177) = false := beq_false_of_ne (by omega)
    have h3 : (j == 179) = false := beq_false_of_ne (by omega)
    have h4 : (j == 180) = false := beq_false_of_ne (by omega)
    have h5 : (j == 178) = false := beq_false_of_ne (by omega)
    simp only [List.lookup, h1, h2, h3, h4, h5, Option.getD_none]
    rfl
  have hne : g 168 ≠ 0 := zeroC_false (cond_of hc hC)
  obtain ⟨hpb, h168, hpos, hle⟩ := X907.pairsB hx0.1.1 hne
  set len := (placedOrder a.layout.placements).length
  have h176 : g' 176 = g 166 := by rw [hg', hgv]; rfl
  have h177 : g' 177 = g 166 + BitVec.ofNat 64 (24 * len) := by
    rw [hg', hgv]
    show BinOp.apply .add .W64 (g 166) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 168)
      (BinOp.apply .mul .W64 (g 168) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [h168, sortEnd_eval]
  have h178 : g' 178 = BitVec.ofNat 64 0 := by rw [hg', hgv]; rfl
  have h179 : g' 179 = g 95 := by rw [hg', hgv]; rfl
  have h180 : g' 180 = g 94 := by rw [hg', hgv]; rfl
  have hw' := writes_of_edgeOk2' hok
  have hbx := XWin.blks (k := k) (cWinV_rs 12) hx0
  obtain ⟨-, hkb, hk1, hgp⟩ := runB_walk h hS8 hRO hA (cWinV_rs 12) (cWinV_dirty 12) hB.2.2.2.1 hr0 hbx.1 hbx.2 hm hw'
  have hbl := hx0.1.2.1
  have hy : Blk σs T sc m0 (g 166, 24 * (g 167).toNat) σ0 st1.data :=
    (hbl.1 _ (by simp [blksPairs]) (by show 0 < 24 * (g 167).toNat; omega)).keep hkb (hbl.1 _ (by simp [blksPairs]) (by show 0 < 24 * (g 167).toNat; omega)).1.1.1 hgp
  have hap := List.pairwise_append.mp hbl.2
  have hap1 := List.pairwise_append.mp (show (LU a g 27 ++ [(g 166, 24 * (g 167).toNat)]).Pairwise BlockApart
    from hap.1)
  have hwy : ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange (g 173) 3360 q := fun q h1 h2 =>
    hap.2.2 (g 166, 24 * (g 167).toNat) (by simp [blksPairs]) _ (List.mem_singleton_self _) q h1 h2
  have hfr : Fresh2 m0 st1.data (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) cL2 g'
      (pB (σB e lf.S) [] (cWinV 12) e.B) := by
    rw [hpB]
    refine fresh2_in h hS8 (B := cL2) (p := rD + 4) rfl (by decide) (xb := g 166) (xn := 24)
      (by rw [Cut.regions_get, cL2_rs, show (rsB (rsWin ++ [(176, 24)]))[rD + 4]? = some (176, 24) from rfl,
        Option.map_some, h176]) (by decide)
      (by have := noWrap_slot (o := 0) (m := 24) hy.1.1.2.2.2.1 (by omega); simpa using this)
      (y := (g 166, 24 * (g 167).toNat)) (fun j hj => inR _ (by omega)) hy.1 fun r2 b2 n2 hne2 hb2 => ?_
    rcases (show r2 < rD + 3 ∨ r2 = rD + 3 ∨ rD + 4 < r2 by omega) with hlt | rfl | hgt
    · exact hregLo h hS8 hA (cWinV_rs 12) rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h83 h87 (B := cL2) (ys := [(173, 3360), (176, 24)])
        cL2_rs (fun j hj => hlow j (by omega)) ((hlow 165 (by omega)).trans (by
          rw [← lcpi1_base hA.m (cWinV_lcpi 12)]
          unfold Env.base
          rw [show env.regions = (cWinV 12).regions g from rfl, Cut.regions_get, cWinV_rs]
          rfl))
        (fun q h1 h2 => hap1.2.2 (g 98, 864) (by simp [LU, LO, L1]) _ (List.mem_singleton_self _) q h2 h1)
        (fun q h1 h2 => hap1.2.2 (g 99, 648) (by simp [LU]) _ (List.mem_singleton_self _) q h2 h1) r2 b2 n2 hlt hb2
    · rw [Cut.regions_get, cL2_rs, show (rsB (rsWin ++ [(176, 24)]))[rD + 3]? = some (173, 3360) from rfl,
        Option.map_some, Option.some.injEq, Prod.mk.injEq, hlow 173 (by omega)] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact .inr ⟨by decide, hwy⟩
    · rw [Cut.regions_get, List.getElem?_eq_none (by show (rsB (rsWin ++ [(176, 24)])).length ≤ r2; exact hgt)] at hb2
      cases hb2
  refine .done _ ⟨g', edgeB (e := e) (X := XWin σs T sc m0 a 192) (X' := XL2 σs T sc m0 a 0)
    (xs := rsWin) (ys := rsWin ++ [(176, 24)]) (dx := [(rD + 3, 0, 3360)]) (ax := []) (bx := []) h hS8 hRO
    (cWinV_rs 12) (cWinV_dirty 12) (cWinV_alookup 12) (cWinV_dirtyIn 12) cL2_rs cL2_bounds cL2_aliases hA
    (fun σ hx => XWin.blks (k := k) (cWinV_rs 12) hx) hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov hfr
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) fun σ _ hx hkb' _ hgp' => ?_⟩
  change XL2 σs T sc m0 a 0 g' σ st1.data
  have hx919 := X919.walk h hS8 hA (cWinV_rs 12) (cWinV_dirty 12) hB.2.2.2.1 hx.1 hm hw' hkb' hgp'
  have hwins : ∀ c < 210, WinE st1.data.dmem (g 173) c := fun c hc =>
    winsE_leaf hm (cWinV_rs 12) hx.2 (by omega) (show noW lf.S (rD + 3) 0 (16 * 192) = true from hnw) (show 16 * 210 ≤ 3360 by omega) hwin c hc
      (by omega)
  refine ⟨hx919.congr fun j hj => hlow j (by omega), hpos, by rw [h176, hlow 166 (by omega)]; simp,
    by rw [h177, hlow 166 (by omega)], initW, 0, by simp [carve], h178, ?_, ?_, ?_⟩
  · rw [h179, hlow 95 (by omega)]
    simp
  · rw [h180, hlow 94 (by omega)]
    simp
  · rw [hlow 173 (by omega), hlow 95 (by omega)]
    exact winsAt_init hwins

omit [Host] in
/-- A block of some byte apart from another is not it. -/
theorem ne_of_apart {x y : BitVec 64 × Nat} (hx : 0 < x.2) (h : BlockApart x y) : x ≠ y := by
  rintro rfl
  exact h x.1 (by unfold InRange; simpa using hx) (by unfold InRange; simpa using hx)

/-- `Blks` across a step that keeps the blocks handed out and `TABLES`' buffers, each block still live. -/
theorem Blks.keep' {L : List (BitVec 64 × Nat)} {σ σ' : RtState} {d d' : MachineData}
    (hb : Blks σs T sc m0 L σ d) (hkb : KeepsB σs T sc m0 σ σ' d d') (hl : ∀ x ∈ L, 0 < x.2 → x ∈ σ'.live)
    (hg : gPowBlocks d'.dmem = gPowBlocks d.dmem) : Blks σs T sc m0 L σ' d' :=
  ⟨fun x hx hp => (hb.1 x hx hp).keep hkb (hl x hx hp) hg, hb.2⟩

omit [Host] in
theorem c1038_rs : c1038.rs = rsB rsWin := rfl
omit [Host] in
theorem c1038_bounds : c1038.bounds = boundsD ++ [] := rfl
omit [Host] in
theorem c1038_aliases : c1038.aliases = aliasD ++ [] := rfl

/-- **The windows' last turn to the placements' end** (`cWinV 12` to `c1038`), with no pairs and no pairs' block:
the windows `initW`. -/
theorem cWinV12_end (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st st1 : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 12) (XWin σs T sc m0 a 192) g st) {lf : Leaf}
    (hm : Match ((cWinV 12).envAt k g st.data) lf.S st1.data) (hc : CondsOk ((cWinV 12).envAt k g st.data) lf.conds)
    (hl : leafOkB (cWinV 12) (tgtWinV 12) (limS2 (cWinV 12)) lf = true)
    (hpc : Stop.Ok ((cWinV 12).envAt k g st.data) k st1 lf.stop)
    (hwin : winsIn lf.S 192 210 = true) (hnw : noW lf.S (rD + 3) 0 3072 = true)
    (hE : edgeTo (cWinV 12) (tgtWinV 12) lf 1038 [(182, .var 95), (183, .var 94)] (rD + 4) = true)
    (hC : hasC lf.conds [(plCap0, true), (zeroC 168, true)] = true) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c1038 (XEnd σs T sc m0 a) g st2) st1 := by
  obtain ⟨⟨⟨hB, σ0, ⟨hr0, hx0⟩, -⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  set env := (cWinV 12).envAt k g st.data
  obtain ⟨hs, hσ, hpB, hok, hcov⟩ := edge_parts (e := { B := c1038, call := some "free" }) rfl hl hE (by decide)
  have hw' : writesWithin lf.S (limS2 (cWinV 12)) = true := writes_of_edgeOk2' hok
  -- no pairs: `placedOrder` empty
  have hzero : g 168 = 0 := by
    have hC' : hasC lf.conds [(zeroC 168, true)] = true := by
      unfold hasC at hC ⊢
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hC ⊢
      exact hC.2
    have := cond_of hc hC'
    simp only [zeroC, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BinOp.apply] at this
    have h' : env.vars 168 = 0 := by simpa using this
    exact h'
  have hL : placedOrder a.layout.placements = [] := by
    have hlen := hx0.1.1.2.2.1
    rw [hzero, show (0 : BitVec 64).toNat = 0 from rfl] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  have hcv : carve (g 94).toNat (placedOrder a.layout.placements) initW 0 = some (initW, 0) := by
    rw [hL]; rfl
  have hwins : ∀ σ, XWin σs T sc m0 a 192 g σ st.data → ∀ c < 210, WinE st1.data.dmem (g 173) c :=
    fun σ hx c hc => winsE_leaf hm (cWinV_rs 12) hx.2 (by omega)
      (show noW lf.S (rD + 3) 0 (16 * 192) = true from hnw) (show 16 * 210 ≤ 3360 by omega) hwin c hc (by omega)
  have hsub : (LU a g 27 ++ [(g 173, 3360)]).Sublist (blksPairs a g ++ [(g 173, 3360)]) :=
    (List.sublist_append_left _ _).append (List.Sublist.refl _)
  · rw [hs] at hpc
    set e : EdgeB := { B := c1038, call := some "free" }
    set g' := gOf (σB e lf.S) env with hg'
    have hgv := σIs_gOf hσ env
    have hlow : ∀ j, j ≠ 182 → j ≠ 183 → g' j = g j := fun j h1 h2 => by
      rw [hg', hgv]
      simp only [List.lookup, show (j == 182) = false from beq_false_of_ne h1,
        show (j == 183) = false from beq_false_of_ne h2, Option.getD_none]
      rfl
    have h182 : g' 182 = g 95 := by rw [hg', hgv]; rfl
    have h183 : g' 183 = g 94 := by rw [hg', hgv]; rfl
    refine .done _ ⟨g', edgeB (e := e) (X := XWin σs T sc m0 a 192) (X' := XEnd σs T sc m0 a)
      (xs := rsWin) (ys := rsWin) (dx := [(rD + 3, 0, 3360)]) (ax := []) (bx := []) h hS8 hRO
      (cWinV_rs 12) (cWinV_dirty 12) (cWinV_alookup 12) (cWinV_dirtyIn 12) c1038_rs c1038_bounds c1038_aliases hA
      (fun σ hx => XWin.blks (k := k) (cWinV_rs 12) hx) hm hpc (fun _ h => absurd h List.not_mem_nil) hok hcov
      (by rw [hpB]; exact fresh2_none (by rw [c1038_rs]; decide))
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) fun σ _ hx hkb' _ hgp' => ?_⟩
    change XEnd σs T sc m0 a g' σ st1.data
    have hx919 := X919.walk h hS8 hA (cWinV_rs 12) (cWinV_dirty 12) hB.2.2.2.1 hx.1 hm hw' hkb' hgp'
    have he : ∀ j < 182, g' j = g j := fun j hj => hlow j (by omega) (by omega)
    refine ⟨hx919.1.1.congr fun j hj => he j (by omega), ?_, ?_, initW, 0, by rw [he 94 (by omega)]; exact hcv,
      by rw [h182, he 95 (by omega)]; simp, by rw [h183, he 94 (by omega)]; simp, ?_⟩
    · rw [LU_congr_lt fun i hi => he i (by omega), he 173 (by omega)]
      exact hx919.2.1.sub hsub
    · rw [he 173 (by omega), he 22 (by omega), he 26 (by omega)]
      exact hx919.2.2
    · rw [he 173 (by omega), he 95 (by omega)]
      exact winsAt_init (hwins σ hx)

end

end

end ProverAsm.Layout.X64.Build
