module

public import ProverAsm.Layout.X64.Build.S2BRun
public import ProverAsm.Layout.X64.Build.S2BWalksWin

/-!
# `split_stack` (S2), its placement loop to the end

The placement loop takes the sorted pairs in turn (`cL2`, `cW`) and sets each column's window: `carve` on `placedOrder`
(`BuildPre`'s `CarveOk`, so no
panic). Past the last pair, or with no pairs, it frees the pairs' block and goes to `c1038` (`XEnd`).

- `carve_at`: `carve` at a pair;
- `X919.walkG`, `win_byte`: the pairs and the windows across a walk;
- `place_free`: `free` of the pairs' block, to `c1038`;
- `cL2_step`, `cW_step`, `place_run`: the loop; `cWinV12_step`: the windows' last turn; `wins_end`: from the join to
`c1038`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Sort (ElemsAt TripleAt)
open ProverAsm.Model.Witness.Columns (Win Buf carve placedOrder committedLen)
open LeanVM.Protocol.Verifier (Placement)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## `carve` -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **`carve` at pair `t`** after the first `t` pairs: the pair's index the slots placed, its slots in `q`, its column
one of the `210`. -/
theorem carve_at (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) (hq : QLen g) {t : Nat} (ht : t <
        (placedOrder a.layout.placements).length)
    {wins : Array Win} {placed : Nat} (hcv : carve (g 94).toNat
        ((placedOrder a.layout.placements).take t) initW 0 = some (wins, placed)) :
    let x := (placedOrder a.layout.placements)[t]
    (∃ rest r, carve (g 94).toNat (x :: rest) wins placed = some r) ∧ x.1 < 210 ∧ x.2.variableCount < 64 ∧
      placed + 2 ^ x.2.variableCount ≤ (g 94).toNat ∧
      carve (g 94).toNat ((placedOrder a.layout.placements).take (t + 1)) initW 0 =
        some (wins.set! x.1 ⟨.stack, placed, 2 ^ x.2.variableCount⟩, placed + 2 ^ x.2.variableCount) := by
  intro x
  obtain ⟨qLen, r, hcl, hcv0⟩ := h.carveOk
  have hqe : qLen = (g 94).toNat := Option.some.inj (hcl.symm.trans (hq.committed h hB))
  subst hqe
  rw [h.nPlacements] at hcv0
  have hdr := carve_drop' (l := placedOrder a.layout.placements) (t := t) hcv0 hcv
  rw [List.drop_eq_getElem_cons ht] at hdr
  obtain ⟨h1, h2, -⟩ := carve_step (i := x.1) (p := x.2) hdr
  obtain ⟨hc1, hc2⟩ := placedOrder_col (List.getElem_mem ht)
  refine ⟨⟨_, _, hdr⟩, by rw [h.nPlacements] at hc1; exact hc1, h.shape.2.2.2 _ _ hc2, h2, ?_⟩
  rw [carve_take ht hcv]
  show carve (g 94).toNat [(x.1, x.2)] wins placed = _
  simp only [carve]
  rw [ite_eq_left ⟨h1, h2⟩]

end

/-! ## Facts -/

theorem shl4 : ∀ i < 210, BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4) = BitVec.ofNat 64
    (16 * i) := by decide +kernel

/-- The windows across memory that keeps their bytes. -/
theorem WinsAt.keep {d d' : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (hw : WinsAt d wa ba wins)
    (hk : ∀ i < 3360, d'.get? (wa + BitVec.ofNat 64 i) = d.get? (wa + BitVec.ofNat 64 i)) : WinsAt d' wa ba wins := by
  obtain ⟨hs, hw⟩ := hw
  have kp : ∀ o, o + 8 ≤ 3360 → ∀ {x : Nat}, UsizeAt d (off wa o) x → UsizeAt d' (off wa o) x := fun o ho x hu =>
    ProverAsm.Runtime.usizeAt_congr hu fun i hi => by
      unfold off
      rw [addr_add]
      exact hk _ (by omega)
  refine ⟨hs, fun c hc => ?_⟩
  have hc' : c < 210 := by rw [hs] at hc; exact hc
  exact ⟨kp _ (by omega) (hw c hc).1, fun hn => kp _ (by omega) ((hw c hc).2 hn)⟩

section
variable [Kraken.Labels]

/-- **At a pair's window** (`cW`), pair `t`: the column's window (ghost 184), its length (181), `q`'s rest past it
(180). -/
def XW (σs : RtState) (m0 : MachineData) (a : BuildArgs) (t : Nat) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  X919 σs m0 a g σ d ∧ g 165 = addrOf ".LCPI325_1" ∧ g 176 = g 166 + BitVec.ofNat 64 (24 * t) ∧
    g 177 = g 166 + BitVec.ofNat 64 (24 * (placedOrder a.layout.placements).length) ∧
    ∃ (ht : t < (placedOrder a.layout.placements).length) (wins : Array Win) (placed : Nat),
      carve (g 94).toNat ((placedOrder a.layout.placements).take t) initW 0 = some (wins, placed) ∧
      g 178 = BitVec.ofNat 64 placed ∧ g 179 = g 95 + BitVec.ofNat 64 (8 * placed) ∧
      g 180 = BitVec.ofNat 64 ((g 94).toNat - (placed + 2 ^ (placedOrder a.layout.placements)[t].2.variableCount)) ∧
      g 175 = BitVec.ofNat 64 (placedOrder a.layout.placements)[t].1 ∧
      g 181 = BitVec.ofNat 64 (2 ^ (placedOrder a.layout.placements)[t].2.variableCount) ∧
      g 184 = g 173 + BitVec.ofNat 64 (16 * (placedOrder a.layout.placements)[t].1) ∧ WinsAt d.dmem (g 173) (baQ
          (g 95)) wins

variable {σs σ : RtState} {m0 d : MachineData} {a : BuildArgs} {g : Nat → BitVec 64}

/-- **The windows' block and the pairs'**: handed out, apart from each other and from the `Vec`s' buffers. -/
structure Two919 (σs : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop where
  win : Blk σs m0 (gbOf g) (g 173, 3360) σ d
  winVec : ∀ q, InRange (g 173) 3360 q → ¬ InRange (g 98) 864 q ∧ ¬ InRange (g 99) 648 q
  pair : 0 < (g 167).toNat → Blk σs m0 (gbOf g) (g 166, 24 * (g 167).toNat) σ d
  pairVec : ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange (g 98) 864 q ∧ ¬ InRange (g 99) 648 q
  pairWin : ∀ q, InRange (g 166) (24 * (g 167).toNat) q → ¬ InRange (g 173) 3360 q

omit [Kraken.Labels] in
theorem X919.two (hx : X919 σs m0 a g σ d) : Two919 σs m0 g σ d := by
  obtain ⟨-, hbl, -⟩ := hx
  have hap := List.pairwise_append.mp hbl.2
  have hap1 := List.pairwise_append.mp (show (LU a g 27 ++ [(g 166, 24 *
      (g 167).toNat)]).Pairwise BlockApart from hap.1)
  have h98 : (g 98, 864) ∈ LU a g 27 := by simp [LU, LO, L1]
  have h99 : (g 99, 648) ∈ LU a g 27 := by simp [LU]
  refine ⟨hbl.1 _ (by simp) (by show 0 < 3360; decide), fun q hq => ⟨fun h => ?_, fun h => ?_⟩,
      fun h0 => hbl.1 _ (by simp [blksPairs])
    (by show 0 < 24 * _; omega), fun q hq => ⟨fun h => ?_, fun h => ?_⟩, fun q hq h => ?_⟩
  · exact hap.2.2 _ (List.mem_append_left _ h98) _ (List.mem_singleton_self _) q h hq
  · exact hap.2.2 _ (List.mem_append_left _ h99) _ (List.mem_singleton_self _) q h hq
  · exact hap1.2.2 _ h98 _ (List.mem_singleton_self _) q h hq
  · exact hap1.2.2 _ h99 _ (List.mem_singleton_self _) q h hq
  · exact hap.2.2 _ (List.mem_append_right _ (List.mem_singleton_self _)) _ (List.mem_singleton_self _) q hq h

end

/-! ## A walk -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {A : Cut2} {xs : List (Nat × Nat)}
  {dx : List (Nat × Nat × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option
      (BitVec 64 → Prop)}
  {S' : SState} {σ : RtState}

/-- **`X919` across a walk** that keeps the pairs' bytes among its extra dirty ranges. -/
theorem X919.walkG (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel) (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) (hx : X919 σs m0 a g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true)
        (hkb : KeepsB σs m0 σ σ st.data st1.data)
    (hP : ∀ q, InRange (g 166) (24 * (g 167).toNat) q → InLim
        (A.envAt k g st.data) dx q → st1.data.dmem.get? q = st.data.dmem.get? q) :
    X919 σs m0 a g σ st1.data := by
  have h2 := hx.two
  obtain ⟨hx907, hbl, hg22⟩ := hx
  refine ⟨X907.keep hx907 hkb (fun _ h => h) fun ps hpb hle =>
    ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.tripleAt_local hpb.2.1 fun t ht => ?_,
        hbl.keep hkb (fun _ h => h), hg22⟩
  rw [List.length_map] at ht
  have hin : InRange (g 166) (24 * (g 167).toNat) (g 166 + BitVec.ofNat 64 t) := inR _ (by omega)
  exact (block_byte h hS8 hA hAr hAd hg56 (X829.blks (env := A.envAt k g st.data) hx907.1).1 (h2.pair (by omega)).1 hin
      (h2.pairVec _ hin).1
    (h2.pairVec _ hin).2 hm hw).elim id (hP _ hin)

/-- **A byte of the windows across a walk**: the same, or in the extra dirty ranges. -/
theorem win_byte (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel) (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel) (hx : X919 σs m0 a g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true) {q : BitVec 64}
        (hq : InRange (g 173) 3360 q) :
    st1.data.dmem.get? q = st.data.dmem.get? q ∨ InLim (A.envAt k g st.data) dx q :=
  block_byte h hS8 hA hAr hAd hg56 (X829.blks (env := A.envAt k g st.data) hx.1.1).1 hx.two.win.1 hq
      (hx.two.winVec q hq).1
    (hx.two.winVec q hq).2 hm hw

omit [Host] in
/-- **A call's leaf** (`callTo A tgt lf c A.ret l n`): its parts. -/
theorem call_parts {A : Cut2} {tgt : Nat → Option EdgeB} {lf : Leaf} {c : Label} {r : Nat} {e : EdgeB} {l : List
    (Nat × Sym)}
    {n : Nat} (hr : A.ret = r) (htgt : tgt r = some e) (hl : leafOkB A tgt (limS2 A) lf = true)
        (hE : callTo A tgt lf c r l n = true) :
    lf.stop = .call c A.ret ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ σIs (σB e lf.S) l = true ∧
      pB (σB e lf.S) (exOf e.res e.resM) A e.B = n ∧
      callOk2 (σB e lf.S) e.res e.resM A e.B (pB (σB e lf.S) (exOf e.res e.resM) A e.B) lf.S
          (limS2 A) e.clim [] = true ∧
      (covL A (pB (σB e lf.S) (exOf e.res e.resM) A e.B) (A.dirty ++ e.clim)).all
        (covered (σB e lf.S) (exOf e.res e.resM) A e.B) = true := by
  subst hr
  unfold callTo callI at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨hs, hrsp⟩, hσ⟩, hpB⟩ := hE
  unfold σAt at hσ
  unfold pAt at hpB
  rw [hs] at hσ hpB
  simp only [htgt, Option.map_some, Option.getD_some] at hσ hpB
  rcases leafOkB_cases hl with ⟨i, hs', -⟩ | ⟨i, e, hs', -⟩ | ⟨l, e', hs', he, hle, hok, hcov⟩
  · rw [hs] at hs'
    cases hs'
  · rw [hs] at hs'
    cases hs'
  · rw [htgt] at he
    cases he
    exact ⟨hs, by simpa using hrsp, hσ, hpB, hok, hcov⟩

/-- What `cL2` asks of its blocks: the allocations' `Vec` buffers, the windows and the pairs' block. -/
theorem XL2_blks {t : Nat} {d : MachineData} (hx : XL2 σs m0 a t g σ d) :
    BlksB σs m0 (cL2.envAt k g d) [(rD + 3, 0, 3360), (rD + 4, 0, 24)] g σ d := by
  have h2 := hx.1.two
  have hlen := hx.1.1.2.2.1
  have ht := hx.2.1
  have hle := hx.1.1.2.2.2.1
  have hp := h2.pair (by omega)
  refine ⟨(X829.blks (env := cL2.envAt k g d) hx.1.1.1).1, fun q hq => ?_⟩
  obtain ⟨u, hu, hrest⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨_, h2.win, inRange_of_inLim (b := g 173) (n := 3360) (by
      show (cL2.regions g)[rD + 3]? = _
      rw [Cut.regions_get, cL2_rs]
      rfl) h2.win.1.1.2.2.2.1 (Nat.le_refl _) ⟨_, List.mem_singleton_self _, hrest⟩⟩
  · have hin := inRange_of_inLim (b := g 176) (n := 24) (by
      show (cL2.regions g)[rD + 4]? = _
      rw [Cut.regions_get, cL2_rs]
      rfl) (by rw [hx.2.2.2.1]; exact noWrap_slot hp.1.1.2.2.2.1 (by omega)) (Nat.le_refl _) ⟨_,
          List.mem_singleton_self _, hrest⟩
    rw [hx.2.2.2.1] at hin
    exact ⟨_, hp, inRange_in (by omega) hin⟩

/-! ## The end: `free` of the pairs' block -/

/-- **`free` of the pairs' block** from the placements' last turn, to `c1038`: the windows `carve`'s on all the pairs.
-/
theorem place_free (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr)
    {zs : List (Nat × Nat)} (hAr : A.rs = rsB ((165, 16) :: zs)) (hAd : A.dirty = dirtyS2 true true ++ dx)
        (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hAin : dirtyIn A = true) (hAi : A.ret = 1038)
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs m0 (A.envAt k g st.data) dx g σ st.data) (hX : ∀ σ,
        X g σ st.data → X919 σs m0 a g σ st.data)
    (h165 : g 165 = addrOf ".LCPI325_1")
    (hzs : ∀ r, rD + 3 ≤ r → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        InRange (g 173) 3360 (b + BitVec.ofNat 64 i))
    {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1
        (.call "free" A.ret))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrdi : reg st1.data .rdi = g 166) (hcap : 0 < (g 167).toNat) {e : EdgeB}
    (heB : e.B = c1038) (hres : e.res = []) (hresM : e.resM = []) (hclim : e.clim = []) (hex : ∀ S,
        e.extra S = []) {va vb : Sym}
    (hσ : σIs (σB e lf.S) [(182, va), (183, vb)] = true) {p : Nat} (hp3 : rD + 3 ≤ p)
    (hpB : pB (σB e lf.S) (exOf e.res e.resM) A e.B = p)
    (hok : callOk2 (σB e lf.S) e.res e.resM A e.B (pB (σB e lf.S) (exOf e.res e.resM) A e.B) lf.S
        (limS2 A) e.clim [] = true)
    (hcov : (covL A (pB (σB e lf.S) (exOf e.res e.resM) A e.B) (A.dirty ++ e.clim)).all
        (covered (σB e lf.S) (exOf e.res e.resM) A e.B) = true)
    {wins : Array Win} {placed : Nat} (hcv : carve (g 94).toNat (placedOrder a.layout.placements) initW 0 = some (wins,
        placed))
    (hva : va.eval (A.envAt k g st.data) = g 95 + BitVec.ofNat 64 (8 * placed))
    (hvb : vb.eval (A.envAt k g st.data) = BitVec.ofNat 64 ((g 94).toNat - placed)) (hW : WinsAt st1.data.dmem (g 173)
        (baQ (g 95)) wins) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c1038 (XEnd σs m0 a) g
        st2) st1 := by
  subst hpB
  rw [hres, hresM] at hp3
  rw [hres, hresM, hclim, heB] at hok hcov
  rw [heB] at hp3
  obtain ⟨⟨hB, -, -, h87⟩, -⟩ := id hA.p
  set env := A.envAt k g st.data with henv
  have hgv := σIs_gOf hσ env
  have he : ∀ {d2 : MachineData} j, j ≠ 182 → j ≠ 183 → gC (σB e lf.S) [] [] env d2 j = g j := fun {d2} j h1 h2 => by
    rw [gC_gok _ _ _ _ d2 j (by simp [exOf])]
    show gOf _ env j = _
    rw [hgv]
    simp only [List.lookup, show (j == 182) = false from beq_false_of_ne h1,
        show (j == 183) = false from beq_false_of_ne h2, Option.getD_none]
    rfl
  have h182 : ∀ {d2 : MachineData}, gC (σB e lf.S) [] [] env d2 182 = va.eval env := fun {d2} => by
    rw [gC_gok _ _ _ _ d2 182 (by simp [exOf])]
    show gOf _ env 182 = _
    rw [hgv]
    rfl
  have h183 : ∀ {d2 : MachineData}, gC (σB e lf.S) [] [] env d2 183 = vb.eval env := fun {d2} => by
    rw [gC_gok _ _ _ _ d2 183 (by simp [exOf])]
    show gOf _ env 183 = _
    rw [hgv]
    rfl
  have hreg2 : env.regions[rD + 2]? = some (addrOf ".LCPI325_1", 16) := by
    show (A.regions g)[rD + 2]? = _
    rw [Cut.regions_get, hAr, ← h165]
    rfl
  -- a cut's region up to `.LCPI325_1` is off a block apart from the `Vec`s' buffers
  have hlo : ∀ {σ : RtState} {y : BitVec 64 × Nat} {d : MachineData}, FreshB σs σ m0 y d → (∀ q,
      InRange y.1 y.2 q → ¬ InRange (g 98) 864 q ∧ ¬ InRange (g 99) 648 q) →
      ∀ r b n, r < rD + 3 → env.regions[r]? = some (b, n) → ∀ i < n,
          ¬ InRange y.1 y.2 (b + BitVec.ofNat 64 i) := fun hf hv r b n hr hrb i hi hin => by
    rcases hregLo h hS8 hA hAr hAl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 (B := A) (g' := g) hAr (fun _ _ => rfl) h165
        (fun q hq => (hv q hq).1)
      (fun q hq => (hv q hq).2) r b n hr hrb with ⟨-, hs⟩ | ⟨-, hs⟩
    · obtain ⟨j, hj, hje⟩ := inRange_eq hin
      have := hs i hi
      rw [hje] at this
      exact src_quiet (hf.1.2.2.2.2 j hj) this.1 this.2
    · exact hs _ hin (inR _ hi)
  have hne : ∀ {σ}, X g σ st.data → ∀ x ∈ LU a g 27 ++ [(g 173, 3360)], 0 < x.2 → x ≠ (g 166,
      24 * (g 167).toNat) := fun hx x hxm hpos hxe => by
    have hbl := (hX _ hx).2.1.2
    have hap := List.pairwise_append.mp hbl
    have hap1 := List.pairwise_append.mp (show (LU a g 27 ++ [(g 166, 24 *
        (g 167).toNat)]).Pairwise BlockApart from hap.1)
    have hs := inR x.1 (j := 0) hpos
    have hs2 := hs
    rw [show InRange x.1 x.2 = InRange (g 166) (24 * (g 167).toNat) by rw [hxe]] at hs2
    rcases List.mem_append.mp hxm with hx1 | hx1
    · exact hap1.2.2 _ hx1 _ (List.mem_singleton_self _) _ hs hs2
    · rw [show InRange x.1 x.2 = InRange (g 173) 3360 by rw [List.mem_singleton.mp hx1]] at hs
      exact (hX _ hx).two.pairWin _ hs2 hs
  have hliv : ∀ {σ σ' : RtState}, X g σ st.data → σ'.live = σ.live.erase (g 166, 24 * (g 167).toNat) →
      ∀ x ∈ LU a g 27 ++ [(g 173, 3360)], 0 < x.2 → x ∈ σ'.live := fun {σ σ'} hx hl x hxm hpos => by
    rw [hl]
    refine (List.mem_erase_of_ne (hne hx x hxm hpos)).mpr ?_
    refine ((hX _ hx).2.1.1 x ?_ hpos).1.1.1
    unfold blksPairs
    rcases List.mem_append.mp hxm with hx1 | hx1
    · exact List.mem_append_left _ (List.mem_append_left _ hx1)
    · exact List.mem_append_right _ hx1
  have hwm : (g 173, 3360) ∈ LU a g 27 ++ [(g 173, 3360)] := List.mem_append_right _ (List.mem_singleton_self _)
  refine freeB h hSr (outP_ok h hS8) hfree (B := c1038) (ys := rsWin) (dx := dx)
      (ax := []) hAr hAd hAl hAa hAin c1038_rsB c1038_bounds
    c1038_aliases hAi.symm (lf := lf) (σl := σB e lf.S) (σB_ge fun q hq =>
        by rw [hex] at hq; exact absurd hq List.not_mem_nil)
    (fun _ _ h => absurd h List.not_mem_nil) hA hb ?_ hm hpc hrsp (y := (g 166, 24 * (g 167).toNat)) hrdi ?_
    (p := pB (σB e lf.S) (exOf [] []) A c1038) ?_ hok hcov ?_
  · intro σ hP hx
    have hx9 := hX σ hx
    refine extraOff_win h hS8 hP hP.rt.1.2.1 fun r hr2 b n hrb i hi => ?_
    rcases (show r = rD + 2 ∨ rD + 3 ≤ r by omega) with rfl | hr3
    · rw [show env.regions[rD + 2]? = _ from hreg2, Option.some.injEq, Prod.mk.injEq] at hrb
      obtain ⟨rfl, rfl⟩ := hrb
      exact .inl (inR _ hi)
    · exact .inr ⟨_, ⟨KeepsB.of_live hP.rt.1.2.1 _ hx9.two.win.1.1 hx9.two.win.1.1.1, hx9.two.win.1.2⟩,
        hzs r hr3 b n hrb i hi⟩
  · intro σ hx
    have h2 := (hX σ hx).two
    refine ⟨h2.pair hcap, gbOf_ne (h2.pair hcap).2.1 (h2.pair hcap).1.2, fun r b n hrb i hi hin => ?_⟩
    rcases Nat.lt_or_ge r (rD + 3) with hr | hr
    · exact hlo (h2.pair hcap).1 h2.pairVec r b n hr hrb i hi hin
    · exact h2.pairWin _ hin (hzs r hr b n hrb i hi)
  · intro σ σ' st2 hx _ hkb hl
    have h2 := (hX σ hx).two
    have hwb := h2.win.keep hkb (hliv hx hl _ hwm (by show 0 < 3360; decide))
    refine fun r hr => (fresh2_in (outP_ok h hS8) (B := c1038) (p := rD + 3) rfl (by decide) (xb := g 173) (xn := 3360)
      (by rw [Cut.regions_get, c1038_rsB, show (rsB rsWin)[rD + 3]? = some (173, 3360) from rfl, Option.map_some, he 173 (by decide) (by decide)])
      (by decide) hwb.1.1.2.2.2.1 (y := (g 173, 3360)) (fun j hj => inR _ hj) hwb.1 fun r2 b2 n2 hne2 hb2 => ?_) r
          (Nat.le_trans hp3 hr)
    rcases (show r2 < rD + 3 ∨ rD + 4 ≤ r2 by omega) with hlt | hge
    · exact hregLo h hS8 hA hAr hAl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 (B := c1038) (ys := [(173, 3360)]) c1038_rsB
        (fun j hj => he j (by omega) (by omega)) ((he 165 (by decide) (by decide)).trans h165) (fun q hq =>
            (h2.winVec q hq).1)
        (fun q hq => (h2.winVec q hq).2) r2 b2 n2 hlt hb2
    · rw [Cut.regions_get, List.getElem?_eq_none (by show (rsB rsWin).length ≤ r2; exact hge)] at hb2
      cases hb2
  · intro σ σ' st2 hx _ hkb hl _ hs12 hla1 hk1 hrsp1
    have hx9 := hX σ hx
    have h2 := hx9.two
    have hE : ∀ j < 182, gC (σB e lf.S) [] [] env st2.data j = g j := fun j hj => he j (by omega) (by omega)
    have hbl := (hx9.2.1.sub (L' := LU a g 27 ++ [(g 173, 3360)]) ((List.sublist_append_left _ _).append
        (List.Sublist.refl _))).keep' hkb (hliv hx hl)
    have hwin : ∀ i < 3360, st2.data.dmem.get? (g 173 + BitVec.ofNat 64 i) = st1.data.dmem.get?
        (g 173 + BitVec.ofNat 64 i) := fun i hi => by
      refine hs12 _ fun hq => ?_
      have hin : InRange (g 173) 3360 (g 173 + BitVec.ofNat 64 i) := inR _ hi
      rcases hq with hq | hq | hq | hq
      · exact hla1.1 _ h2.win.1.1.1 i hi hq
      · exact (fresh_byte h hS8 h2.win.1.1 hin).1 (below_ret (Fragment.callee_scratch h.rtPre.1 hSr hrsp1 hq).1)
      · exact h2.pairWin _ hq hin
      · have := hk1 _ (h2.win.1.1.2.2.1 i hi)
        rw [Option.isNone_iff_eq_none.mp hq] at this
        cases this
    refine ⟨X829.congr ⟨hx9.1.1.1, hx9.1.1.2.1, hbl.sub (List.sublist_append_left _ _)⟩ fun j hj => hE j (by omega),
        (hE 165 (by omega)).trans h165, ?_, ?_, wins, placed, ?_, ?_, ?_, ?_⟩
    · rw [LU_congr_lt fun i hi => hE i (by omega), hE 173 (by omega), gbOf_lt hE (by omega)]
      exact hbl
    · rw [hE 173 (by omega), hE 22 (by omega), hE 26 (by omega)]
      exact hx9.2.2
    · rw [hE 94 (by omega)]
      exact hcv
    · rw [h182, hE 95 (by omega)]
      exact hva
    · rw [h183, hE 94 (by omega)]
      exact hvb
    · rw [hE 173 (by omega), hE 95 (by omega)]
      exact hW.keep hwin

end

end

end ProverAsm.Layout.X64.Build
