module

public import ProverAsm.Layout.X64.Build.S2BLoop

/-!
# `split_stack` (S2), its placement loop's run

- `cL2_step`: a pair's checks pass; to its column's window (`cW`, `XW`);
- `cW_step`: the window set; to the next pair, or `free` and `c1038`;
- `place_run`: the loop from its first pair; `cWinV12_step`: the windows' last turn; `wins_end`: from the join to
`c1038`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Sort (ElemsAt TripleAt)
open ProverAsm.Model.Witness.Columns (Win Buf carve placedOrder)
open LeanVM.Protocol.Verifier (Placement)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

theorem cW_rs : cW.rs = rsB (rsC ++ [(184, 16)]) := rfl
theorem cW_dirty : cW.dirty = dirtyS2 true true ++ [(rD + 3, 0, 16)] := rfl
theorem cW_alookup : cW.aliases.lookup inTaskS = some (4, 0) := rfl
theorem cW_dirtyIn : dirtyIn cW = true := by decide +kernel
theorem loop_born : rD + 3 ∈ cW.born ∧ rD + 3 ∈ cL2.born ∧ rD + 4 ∈ cL2.born := by decide

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64} {st st1
      : MachineState}
  {Stp : MachineState → Prop}

omit [Host] in
/-- The pairs' count and capacity at a cut of the loop. -/
theorem X919.cap {σ : RtState} {d : MachineData} (hx : X919 σs m0 a g σ d) (h0 : 0 <
    (placedOrder a.layout.placements).length) :
    (placedOrder a.layout.placements).length ≤ (g 167).toNat ∧ 24 * (g 167).toNat < 2 ^ 63 ∧
      ElemsAt TripleAt 24 d.dmem (g 166) ((placedOrder a.layout.placements).map tri) := by
  have hlen := hx.1.2.2.1
  obtain ⟨hpb, -, -, hle⟩ := X907.pairsB hx.1 fun h => by rw [h] at hlen; simp at hlen; omega
  exact ⟨hle, hpb.2.2.1, hpb.2.1⟩

/-- **The loop's head** at pair `t`: `BuildPre`'s `CarveOk` passes its three checks. -/
theorem cL2_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {t : Nat}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 cL2 (XL2 σs m0 a t) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 cW (XW σs m0 a t) g st2)
        st := by
  refine walkStepB hp hA wL2G_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  obtain ⟨⟨hB, -, -, h87⟩, hD, σ, hr, hbuf, hx9, ht, h165, h176, h177, wins, placed, hcv, h178, h179, h180,
      hW⟩ := id hA.p
  obtain ⟨⟨rest, r, hcs⟩, hi, hv, hfit, hcv1⟩ := carve_at h hB hx9.1.1.1.1 ht hcv
  obtain ⟨hle, hcap2, hel⟩ := hx9.cap (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
  set x := (placedOrder a.layout.placements)[t] with hxe
  have h2 := hx9.two
  have hpr := h2.pair (by omega)
  set env := cL2.envAt k g st.data with henv
  have hreg3 : env.regions[rD + 3]? = some (g 173, 3360) := by
    show (cL2.regions g)[rD + 3]? = _
    rw [Cut.regions_get, cL2_rs]
    rfl
  have hreg4 : env.regions[rD + 4]? = some (g 176, 24) := by
    show (cL2.regions g)[rD + 4]? = _
    rw [Cut.regions_get, cL2_rs]
    rfl
  have hb3 := Env.base_eq hreg3
  have hb4 := Env.base_eq hreg4
  obtain ⟨e0, e8, e16⟩ := hel t (by rw [List.length_map]; exact ht)
  rw [List.getElem_map, ← hxe, show off (g 166) (24 * t) = g 176 from h176.symm] at e0 e8 e16
  have l0 : (Sym.load (rD + 4) 0 8).eval env = BitVec.ofNat 64 x.1 := load_usize hb4 (by
    rw [show off (g 176) 0 = g 176 by simp [off]]
    exact e0)
  have l8 : (Sym.load (rD + 4) 8 8).eval env = BitVec.ofNat 64 x.2.variableCount := load_usize hb4 e8
  have l16 : (Sym.load (rD + 4) 16 8).eval env = BitVec.ofNat 64 x.2.index := load_usize hb4 e16
  have hE := cL2_noPanic hc hf (i := x.1) (p := x.2) hcs (g 94).isLt hi hv l0 l8 l16 h178 h180
  obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := { B := cW, extra := fun _ => [(173, .ptr (rD + 3) 0),
      (184, .bin .add .W64 (.ptr (rD + 3) 0) (.bin .shl .W64 (.load (rD + 4) 0 8) (.lit 4)))] }) rfl hl hE (by decide)
  rw [hst] at hpc
  set e : EdgeB := { B := cW, extra := fun _ => [(173, .ptr (rD + 3) 0),
      (184, .bin .add .W64 (.ptr (rD + 3) 0) (.bin .shl .W64 (.load (rD + 4) 0 8) (.lit 4)))] }
  have hw := writes_of_edgeOk2 hok
  unfold fL2 at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨hn3, hn4⟩, -⟩ := hf
  have hx0 : XL2 σs m0 a t g σ st.data := ⟨hx9, ht, h165, h176, h177, wins, placed, hcv, h178, h179, h180, hW⟩
  obtain ⟨-, hkb, -⟩ := runB_walk h hS8 hA cL2_rs cL2_dirty hB.2.2.2.1 hr hD hbuf (XL2_blks hx0) hm hw
  have hwin : ∀ i < 3360, st1.data.dmem.get? (g 173 + BitVec.ofNat 64 i) = st.data.dmem.get?
      (g 173 + BitVec.ofNat 64 i) := fun i hi => by
    have := noW_byte hm hn3 hreg3 (by omega) hi
    rw [Nat.zero_add] at this
    exact this
  have hgv := σIs_gOf hσ env
  have hlow := g_low 173 (env := env) hσ rfl
  set g' := gOf (σB e lf.S) env with hg'
  have h173 : g' 173 = g 173 := by
    refine (hgv 173).trans ?_
    show env.base (rD + 3) + BitVec.ofInt 64 0 = _
    rw [hb3]
    simp
  have he : ∀ j < 174, g' j = g j := fun j hj => by
    rcases (show j < 173 ∨ j = 173 by omega) with hj | rfl
    · exact hlow j hj
    · exact h173
  have h184 : g' 184 = g 173 + BitVec.ofNat 64 (16 * x.1) := by
    refine (hgv 184).trans ?_
    show BinOp.apply .add .W64 (env.base (rD + 3) + BitVec.ofInt 64 0) (BinOp.apply .shl .W64 ((Sym.load
        (rD + 4) 0 8).eval env) (BitVec.ofNat 64 4)) = _
    rw [l0, shl4 _ hi, hb3]
    simp [BinOp.apply]
  have h175 : g' 175 = BitVec.ofNat 64 x.1 := (hgv 175).trans l0
  have h181 : g' 181 = BitVec.ofNat 64 (2 ^ x.2.variableCount) := by
    refine (hgv 181).trans ?_
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) ((Sym.load (rD + 4) 8 8).eval env) = _
    rw [l8, pow2_eval hv]
  have h176' : g' 176 = g 176 := by
    refine (hgv 176).trans ?_
    show env.base (rD + 4) + BitVec.ofInt 64 0 = _
    rw [hb4]
    simp
  have h180' : g' 180 = BitVec.ofNat 64 ((g 94).toNat - (placed + 2 ^ x.2.variableCount)) := by
    refine (hgv 180).trans ?_
    show BinOp.apply .sub .W64 (g 180) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) ((Sym.load
        (rD + 4) 8 8).eval env)) = _
    rw [l8, pow2_eval hv, h180]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ofNat_sub (by omega), Nat.sub_sub]
  refine .done _ ⟨g', edgeB (e := e) (X := XL2 σs m0 a t) (X' := XW σs m0 a t) (xs := rsWin ++ [(176, 24)])
      (ys := rsC ++ [(184, 16)])
    (dx := [(rD + 3, 0, 3360), (rD + 4, 0, 24)]) (ax := [(winS, rD + 3, 0)]) (bx := [(.var 175,
        210)]) h hS8 cL2_rs cL2_dirty cL2_alookup cL2_dirtyIn
    cW_rs rfl rfl hA (fun σ hx => XL2_blks hx) hm hpc ?_ hok hcov ?_ ?_ ?_ fun σ' _ hx hkb' _ => ?_⟩
  · intro q hq
    simp only [e, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show 93 ≤ 173; decide
    · show 93 ≤ 184; decide
  · rw [hpB]
    have hwb := h2.win.keep hkb h2.win.1.1.1
    refine fresh2_in (outP_ok h hS8) (B := cW) (p := rD + 3) rfl loop_born.1 (xb := g' 184) (xn := 16)
        (by rw [Cut.regions_get, cW_rs]; rfl)
      (by decide) (by rw [h184]; exact noWrap_slot hwb.1.1.2.2.2.1 (by show 16 * x.1 + 16 ≤ 3360; omega)) (y := (g 173,
          3360))
      (fun j hj => by rw [h184]; exact inR2 _ (by omega)) hwb.1 fun r2 b2 n2 hne2 hb2 => ?_
    rcases (show r2 < rD + 3 ∨ rD + 4 ≤ r2 by omega) with hlt | hge
    · exact hregLo h hS8 hA cL2_rs rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 (B := cW) (ys := [(184, 16)]) cW_rs
        (fun j hj => he j (by omega)) ((he 165 (by omega)).trans h165) (fun q hq => (h2.winVec q hq).1)
        (fun q hq => (h2.winVec q hq).2) r2 b2 n2 hlt hb2
    · rw [Cut.regions_get, List.getElem?_eq_none (by show (rsB (rsC ++ [(184, 16)])).length ≤ r2; exact hge)] at hb2
      cases hb2
  · intro q hq
    rw [List.mem_singleton.mp hq]
    show BinOp.apply .add .W64 (g' 173) (BinOp.apply .shl .W64 (g' 175) (BitVec.ofNat 64 4)) =
      ((cW.regions g')[rD + 3]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
    rw [h175, shl4 _ hi, h173, Cut.regions_get, cW_rs, show (rsB (rsC ++ [(184, 16)]))[rD + 3]? = some (184,
        16) from rfl, Option.map_some,
      Option.map_some, Option.getD_some, h184]
    simp [BinOp.apply]
  · intro q hq
    rw [List.mem_singleton.mp hq]
    show (g' 175).toNat < 210
    rw [h175, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · have hx1 : X919 σs m0 a g σ' st1.data := X919.walkG h hS8 hA cL2_rs cL2_dirty hB.2.2.2.1 hx.1 hm hw hkb' fun q hq
      hl => by
      obtain ⟨u, hu, b, n, hub, h1, h3⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact absurd (inRange_of_inLim hreg3 h2.win.1.1.2.2.2.1 (Nat.le_refl _) ⟨_, List.mem_singleton_self _, b, n,
          hub, h1, h3⟩) (h2.pairWin q hq)
      · have hin := inRange_of_inLim hreg4 (by rw [h176]; exact noWrap_slot hpr.1.1.2.2.2.1 (by omega)) (Nat.le_refl _)
          ⟨_, List.mem_singleton_self _, b, n, hub, h1, h3⟩
        obtain ⟨j, hj, rfl⟩ := inRange_eq hin
        have := noW_byte hm hn4 hreg4 (by omega) hj
        rw [Nat.zero_add] at this
        exact this
    show XW σs m0 a t g' σ' st1.data
    refine ⟨hx1.congr he, (he 165 (by omega)).trans h165, ?_, ?_, ht, wins, placed, ?_, ?_, ?_, ?_, h175, h181, ?_, ?_⟩
    · rw [h176', he 166 (by omega)]
      exact h176
    · rw [he 166 (by omega)]
      exact (hgv 177).trans h177
    · rw [he 94 (by omega)]
      exact hcv
    · exact (hgv 178).trans h178
    · rw [he 95 (by omega)]
      exact (hgv 179).trans h179
    · rw [he 94 (by omega)]
      exact h180'
    · rw [h173]
      exact h184
    · rw [h173, he 95 (by omega)]
      exact hW.keep hwin

/-- **The column's window set** (`cW`), pair `t`: to the next pair, or past the last to `c1038`. -/
theorem cW_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr) {t : Nat} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 cW (XW σs m0 a t) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 cL2 (XL2 σs m0 a (t + 1))
        g st2) ∨
      ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1038 (XEnd σs m0 a) g st2) st := by
  refine walkStepB hp hA wWinG_ok fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  obtain ⟨⟨hB, -, -, h87⟩, hD, σ, hr, hbuf, hx9, h165, h176, h177, ht, wins, placed, hcv, h178, h179, h180, h175, h181,
      h184, hW⟩ := id hA.p
  obtain ⟨-, hi, hv, hfit, hcv1⟩ := carve_at h hB hx9.1.1.1.1 ht hcv
  obtain ⟨hle, hcap2, hel⟩ := hx9.cap (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
  set x := (placedOrder a.layout.placements)[t] with hxe
  have h2 := hx9.two
  have hpr := h2.pair (by omega)
  have hnwW : NoWrap (g 173) 3360 := h2.win.1.1.2.2.2.1
  set env := cW.envAt k g st.data with henv
  have hreg3 : ∀ g, (cW.envAt k g st.data).regions[rD + 3]? = some (g 184, 16) := fun g => by
    show (cW.regions g)[rD + 3]? = _
    rw [Cut.regions_get, cW_rs]
    rfl
  have hwL : ∀ {σ}, XW σs m0 a t g σ st.data → ∀ q, InLim env [(rD + 3, 0,
      16)] q → InRange (g 173 + BitVec.ofNat 64 (16 * x.1)) 16 q := fun hx q hq => by
    rw [← h184]
    exact inRange_of_inLim (hreg3 g) (by rw [h184]; exact noWrap_slot hnwW (by omega)) (Nat.le_refl _) hq
  have hwL3 : ∀ {σ}, XW σs m0 a t g σ st.data → ∀ q, InLim env [(rD + 3, 0,
      16)] q → InRange (g 173) 3360 q := fun hx q hq =>
    inRange_in (by omega) (hwL hx q hq)
  have hb : ∀ σ, XW σs m0 a t g σ st.data → BlksB σs m0 env [(rD + 3, 0, 16)] g σ st.data := fun σ hx =>
    ⟨(X829.blks (env := env) hx.1.1.1).1, fun q hq => ⟨_, hx.1.two.win, hwL3 hx q hq⟩⟩
  have hx0 : XW σs m0 a t g σ st.data := ⟨hx9, h165, h176, h177, ht, wins, placed, hcv, h178, h179, h180, h175, h181,
      h184, hW⟩
  unfold fWin at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨⟨hw0, hw8⟩, hf⟩ := hf
  have hw : writesWithin lf.S (limS2 cW) = true := by
    rcases hf with (⟨hE, -⟩ | ⟨hE, -⟩) | ⟨⟨hE, -⟩, -⟩
    · exact edge_writes (e := { B := cL2 }) rfl hl hE (by decide)
    · exact edge_writes (e := { B := c1038, call := some "free" }) rfl hl hE (by decide)
    · exact writes_of_callOk2 (call_parts (e := { B := c1038, call := some "free" }) rfl rfl hl hE).2.2.2.2.1
  -- the window written
  have hW1 : WinsAt st1.data.dmem (g 173) (baQ (g 95)) (wins.set! x.1 ⟨.stack, placed, 2 ^ x.2.variableCount⟩) := by
    refine winsAt_set hW hi ?_ ?_ fun c' hc' hne i hi' => ?_
    · have := usize_of_words hm hw8 (hreg3 g) (by omega) (x := 2 ^ x.2.variableCount) (by
        show (g 181).toNat = _
        rw [h181, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hv)])
      rw [h184, show off (g 173 + BitVec.ofNat 64 (16 * x.1)) 8 = off (g 173)
          (16 * x.1 + 8) from addr_add _ _ _] at this
      exact this
    · have := usize_of_words hm hw0 (hreg3 g) (by omega) (x := (g 95 + BitVec.ofNat 64 (8 * placed)).toNat) (by
        show (g 179).toNat = _
        rw [h179])
      rw [h184, show off (g 173 + BitVec.ofNat 64 (16 * x.1)) 0 = off (g 173)
          (16 * x.1 + 0) from addr_add _ _ _] at this
      exact this
    · refine (win_byte h hS8 hA cW_rs cW_dirty hB.2.2.2.1 hx9 hm hw (inR _ (by omega))).elim id fun hq => ?_
      obtain ⟨j, hj, he⟩ := inRange_eq (hwL hx0 _ hq)
      rw [addr_add] at he
      unfold NoWrap at hnwW
      have e := congrArg BitVec.toNat he
      rw [toNat_addNoCarry (by omega), toNat_addNoCarry (by omega)] at e
      omega
  have hva : (Sym.bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))).eval env =
      g 95 + BitVec.ofNat 64 (8 * (placed + 2 ^ x.2.variableCount)) := by
    show BinOp.apply .add .W64 (g 179) (BinOp.apply .mul .W64 (g 181) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h179, h181, ← BitVec.ofNat_mul, addr_add, show 8 * placed + 2 ^ x.2.variableCount * 8 = 8 *
        (placed + 2 ^ x.2.variableCount) by omega]
  have hend : plEndW.eval env = !decide (t + 1 = (placedOrder a.layout.placements).length) := by
    simp only [plEndW, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [show env.vars 176 = g 176 from rfl, show env.vars 177 = g 177 from rfl, h176, h177, BitVec.add_comm, addr_add]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.add_right_inj, ofNat_inj (by omega) (by omega)]
    omega
  have hcap0 : plCap0.eval env = false := by
    simp only [plCap0, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [show env.vars 167 = g 167 from rfl, beq_eq_false_iff_ne]
    intro h0
    rw [h0] at hle
    simp at hle
    rw [hle] at ht
    exact absurd ht (Nat.not_lt_zero _)
  rcases hf with (⟨hE, hC⟩ | ⟨hE, hC⟩) | ⟨⟨hE, hrdi⟩, hC⟩
  · have hnx := cond_of hc hC
    rw [hend] at hnx
    have ht1 : t + 1 < (placedOrder a.layout.placements).length := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnx
      omega
    obtain ⟨hst, hσ, hpB, hok, hcov⟩ := edge_parts (e := { B := cL2 }) rfl hl hE (by decide)
    rw [hst] at hpc
    set e : EdgeB := { B := cL2 }
    obtain ⟨-, hkb, -⟩ := runB_walk h hS8 hA cW_rs cW_dirty hB.2.2.2.1 hr hD hbuf (hb σ hx0) hm hw
    have hgv := σIs_gOf hσ env
    have he := g_low 176 (env := env) hσ rfl
    set g' := gOf (σB e lf.S) env with hg'
    have h176' : g' 176 = g 166 + BitVec.ofNat 64 (24 * (t + 1)) := by
      refine (hgv 176).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 176) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h176, BitVec.add_comm, addr_add, show 24 * t + 24 = 24 * (t + 1) by omega]
    refine .done _ (.inl ⟨g', edgeB (e := e) (X := XW σs m0 a t) (X' := XL2 σs m0 a (t + 1)) (xs := rsC ++ [(184, 16)])
        (ys := rsWin ++ [(176, 24)])
      (dx := [(rD + 3, 0, 16)]) (ax := []) (bx := []) h hS8 cW_rs cW_dirty cW_alookup cW_dirtyIn cL2_rs cL2_bounds
          cL2_aliases hA hb hm hpc
      (fun _ h => absurd h List.not_mem_nil) hok hcov ?_ (fun _ h => absurd h List.not_mem_nil)
          (fun _ h => absurd h List.not_mem_nil)
      fun σ' _ hx hkb' _ => ?_⟩)
    · rw [hpB]
      have hwb := h2.win.keep hkb h2.win.1.1.1
      have hpb := hpr.keep hkb hpr.1.1.1
      have hlo : ∀ {y : BitVec 64 × Nat}, (∀ q, InRange y.1 y.2 q → ¬ InRange (g 98) 864 q ∧ ¬ InRange
          (g 99) 648 q) → _ := fun {y} hy =>
        hregLo h hS8 hA cW_rs rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 (B := cL2) (ys := [(173, 3360),
            (176, 24)]) cL2_rs (g' := g') (y := y)
          (fun j hj => he j (by omega)) ((he 165 (by omega)).trans h165) (fun q hq => (hy q hq).1) (fun q hq =>
              (hy q hq).2)
      have r3 : (cL2.regions g')[rD + 3]? = some (g 173, 3360) := by
        rw [Cut.regions_get, cL2_rs, show (rsB (rsWin ++ [(176, 24)]))[rD + 3]? = some (173, 3360) from rfl,
            Option.map_some, he 173 (by omega)]
        rfl
      refine fresh2_inAt (outP_ok h hS8) (B := cL2) (p := rD + 3) loop_born.2.1 r3 (by decide) hwb.1.1.2.2.2.1
          (y := (g 173, 3360))
        (fun j hj => inR _ hj) hwb.1 (fun r2 b2 n2 hlt hb2 => hlo h2.winVec r2 b2 n2 hlt hb2) ?_
      refine fresh2_in (outP_ok h hS8) (B := cL2) (p := rD + 4) rfl loop_born.2.2 (xb := g' 176) (xn := 24)
          (by rw [Cut.regions_get, cL2_rs]; rfl)
        (by decide) (by rw [h176']; exact noWrap_slot hpb.1.1.2.2.2.1 (by omega)) (y := (g 166, 24 * (g 167).toNat))
        (fun j hj => by rw [h176']; exact inR2 _ (by omega)) hpb.1 fun r2 b2 n2 hne2 hb2 => ?_
      rcases (show r2 < rD + 3 ∨ r2 = rD + 3 ∨ rD + 5 ≤ r2 by omega) with hlt | rfl | hge
      · exact hlo h2.pairVec r2 b2 n2 hlt hb2
      · rw [r3, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact .inr ⟨by decide, h2.pairWin⟩
      · rw [Cut.regions_get, List.getElem?_eq_none (by show (rsB (rsWin ++ [(176, 24)])).length ≤ r2; exact hge)] at hb2
        cases hb2
    · have hx1 : X919 σs m0 a g σ' st1.data := X919.walkG h hS8 hA cW_rs cW_dirty hB.2.2.2.1 hx.1 hm hw hkb' fun q hq
        hq2 =>
        absurd (hwL3 hx q hq2) (h2.pairWin q hq)
      show XL2 σs m0 a (t + 1) g' σ' st1.data
      refine ⟨hx1.congr fun j hj => he j (by omega), ht1, (he 165 (by omega)).trans h165, ?_, ?_,
        wins.set! x.1 ⟨.stack, placed, 2 ^ x.2.variableCount⟩, placed + 2 ^ x.2.variableCount, ?_, ?_, ?_, ?_, ?_⟩
      · rw [he 166 (by omega)]
        exact h176'
      · rw [he 166 (by omega)]
        exact (hgv 177).trans h177
      · rw [he 94 (by omega)]
        exact hcv1
      · refine (hgv 178).trans ?_
        show BinOp.apply .add .W64 (g 181) (g 178) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h181, h178, ← BitVec.ofNat_add, Nat.add_comm]
      · rw [he 95 (by omega)]
        exact (hgv 179).trans hva
      · rw [he 94 (by omega)]
        exact (hgv 180).trans h180
      · rw [he 173 (by omega), he 95 (by omega)]
        exact hW1
  · have := cond_of hc (hasC_two hC).1
    rw [hcap0] at this
    cases this
  · have hnx := cond_of hc (hasC_two hC).2
    rw [hend] at hnx
    have ht1 : t + 1 = (placedOrder a.layout.placements).length := by simpa using hnx
    have hcvE : carve (g 94).toNat (placedOrder a.layout.placements) initW 0 =
        some (wins.set! x.1 ⟨.stack, placed, 2 ^ x.2.variableCount⟩, placed + 2 ^ x.2.variableCount) := by
      rw [ht1, List.take_length] at hcv1
      exact hcv1
    obtain ⟨hst, hrsp, hσ, hpB, hok, hcov⟩ := call_parts (e := { B := c1038, call := some "free" }) rfl rfl hl hE
    rw [hst] at hpc
    exact (place_free (e := { B := c1038, call := some "free" }) h hS8 hSr hfree (zs := [(184,
        16)]) cW_rs cW_dirty rfl cW_alookup cW_dirtyIn rfl hA hb
      (fun _ hx => hx.1) h165 (fun r hr b n hrb i hi' => by
        rcases (show r = rD + 3 ∨ rD + 4 ≤ r by omega) with rfl | hge
        · rw [hreg3 g, Option.some.injEq, Prod.mk.injEq] at hrb
          obtain ⟨rfl, rfl⟩ := hrb
          rw [h184]
          exact inR2 _ (by omega)
        · rw [show env.regions = cW.regions g from rfl, Cut.regions_get,
            List.getElem?_eq_none (by show (rsB (rsC ++ [(184, 16)])).length ≤ r; exact hge)] at hrb
          cases hrb)
      hm hpc hrsp (hm.regs _ _ (beq_iff_eq.mp hrdi)) (by omega) rfl rfl rfl rfl (fun _ => rfl) hσ
          (Nat.le_refl _) hpB hok hcov hcvE hva h180 hW1).mono
      fun _ h => .inr h

/-- **The placement loop** from pair `t`: to `c1038`. -/
theorem place_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr) : ∀ n t, t + n = (placedOrder a.layout.placements).length → ∀ {g : Nat → BitVec 64} {st
        : MachineState},
      AtQ cold rt S σs T pool wp cell sc a k tb m0 cL2 (XL2 σs m0 a t) g st →
      Eventually (step1 Host.exe) (fun st2 => ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1038 (XEnd σs m0 a) g
          st2) st := by
  intro n
  induction n with
  | zero =>
    intro t ht g st hA
    obtain ⟨-, -, σ, -, -, -, h1, -⟩ := id hA.p
    omega
  | succ n ih =>
    intro t ht g st hA
    exact (cL2_step hp h hS8 hA).bind fun _ ⟨_, h1⟩ => (cW_step hp h hS8 hSr hfree h1).bind fun _ h2 =>
      h2.elim (fun ⟨_, h2⟩ => ih (t + 1) (by omega) h2) fun h => .done _ h

/-- **The windows' last turn** to `c1038`. -/
theorem cWinV12_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr) (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 (cWinV 12) (XWin σs m0 a 192) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1038 (XEnd σs m0 a) g
        st2) st := by
  refine walkStepB hp hA (wWinV_ok 12 le_rfl) fun lf hl hf st1 ⟨hm, hc, hpc⟩ => ?_
  unfold fWinV at hf
  rw [ite_eq_right (show ¬ (12 < 12) by decide)] at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨⟨hwin, hnw⟩, (⟨hE, hC⟩ | ⟨hE, hC⟩) | ⟨⟨hE, hrdi⟩, hC⟩⟩ := hf
  · exact (cWinV12_cL2 h hS8 hA hm hc hl hpc hwin hnw hE hC).bind fun _ ⟨_,
      h1⟩ => place_run hp h hS8 hSr hfree _ 0 (Nat.zero_add _) h1
  · exact cWinV12_end h hS8 hA hm hc hl hpc hwin hnw hE hC
  · obtain ⟨-, -, σ, -, -, hx0⟩ := id hA.p
    have hzero : g 168 = 0 := by
      have := cond_of hc (hasC_two hC).2
      simp only [zeroC, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BinOp.apply, ext_W64, BitVec.and_self,
          beq_iff_eq] at this
      exact this
    have hcap : 0 < (g 167).toNat := by
      have := cond_of hc (hasC_two hC).1
      simp only [plCap0, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne] at this
      have h' : g 167 ≠ 0 := this
      exact Nat.pos_of_ne_zero fun h0 => h' (BitVec.eq_of_toNat_eq h0)
    have hL : placedOrder a.layout.placements = [] := by
      have hlen := hx0.1.1.2.2.1
      rw [hzero, show (0 : BitVec 64).toNat = 0 from rfl] at hlen
      exact List.eq_nil_of_length_eq_zero hlen.symm
    obtain ⟨hst, hrsp, hσ, hpB, hok, hcov⟩ := call_parts (e := { B := c1038, call := some "free" }) rfl rfl hl hE
    rw [hst] at hpc
    have h165 : g 165 = addrOf ".LCPI325_1" := g165_of hA (cWinV_lcpi 12) (cWinV_rs 12)
    refine place_free (e := { B := c1038, call := some "free" }) (placed := 0) h hS8 hSr hfree (zs := [(173, 3360)])
        (cWinV_rs 12) (cWinV_dirty 12) rfl
      (cWinV_alookup 12) (cWinV_dirtyIn 12) rfl hA (fun σ hx => XWin.blks (k := k) (cWinV_rs 12) hx)
          (fun _ hx => hx.1) h165
      (fun r hr b n hrb i hi' => ?_) hm hpc hrsp (hm.regs _ _ (beq_iff_eq.mp hrdi)) hcap rfl rfl rfl rfl
          (fun _ => rfl) hσ (Nat.le_succ _) hpB hok hcov
      (wins := initW) (by rw [hL]; rfl) (by show g 95 = _; simp) (by show g 94 = _; simp)
      (winsAt_init fun c hc' => winsE_leaf hm (cWinV_rs 12) hx0.2 (by omega) (show noW lf.S (rD + 3) 0
          (16 * 192) = true from hnw)
        (show 16 * 210 ≤ 3360 by omega) hwin c hc' (by omega))
    rw [show ((cWinV 12).envAt k g st.data).regions = (cWinV 12).regions g from rfl, Cut.regions_get, cWinV_rs] at hrb
    rcases (show r = rD + 3 ∨ rD + 4 ≤ r by omega) with rfl | hge
    · rw [show (rsB rsWin)[rD + 3]? = some (173, 3360) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hrb
      obtain ⟨rfl, rfl⟩ := hrb
      exact inR _ hi'
    · rw [List.getElem?_eq_none (by show (rsB rsWin).length ≤ r; exact hge)] at hrb
      cases hrb

/-- **From the join to `c1038`**, with the windows' allocation `hleg`, or a stop. -/
theorem wins_endL (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S)
    (hleg : WLeg Stp cold rt S σs T pool wp cell tb sc m0 a k) (hfree : FreeSpec rt Sr)
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1038 (XEnd σs m0 a) g
        st2) ∨
        Stp st2) st :=
  (join_winsL hp h hS8 hleg hA).bind fun _ h1 => h1.elim
    (fun ⟨_, h1⟩ => (cWinV12_step hp h hS8 hSr hfree h1).mono fun _ h => .inl h)
    fun h => .done _ (.inr h)

/-- **From the join to `c1038`**, or a stop (the windows' allocation failed). -/
theorem wins_end [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S)
    (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b
    (X907 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1038 (XEnd σs m0 a) g
        st2) ∨
        Stp st2) st :=
  wins_endL hp h hS8 hSr (wleg hp h hS8 hSr hal) hfree hA

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.wins_end
