module

public import ProverAsm.Layout.X64.Build.S2BLoopRun
public import ProverAsm.Layout.X64.Build.S2BInsRun
public import ProverAsm.Layout.X64.Build.S2BScanRun
public import ProverAsm.Layout.X64.Build.S2Chain
public import ProverAsm.Layout.X64.Build.S2BWalks
public import ProverAsm.Layout.X64.Build.S2BWalksA
public import ProverAsm.Layout.X64.Build.S2BWalksB
public import ProverAsm.Layout.X64.Build.S2BWalksBR
public import ProverAsm.Layout.X64.Build.S2BWalksM1
public import ProverAsm.Layout.X64.Build.S2BWalksM1b
public import ProverAsm.Layout.X64.Build.S2BWalksP
public import ProverAsm.Layout.X64.Build.S2BWalksRv
public import ProverAsm.Layout.X64.Build.Front
public meta import ProverAsm.Layout.X64.Build.S2BChk
import ProverAsm.Heavy

/-!
# `split_stack` (S2): from `c339` to `c1038`

`s2_run`: the allocations, the placements' scan, the sort, the windows and the placement loop, from the end of
`g_powers`' dispatch (`PF`) to the pad
tail's dispatch (`PE`), or a stop. `build_1038` composes it with `front_run`: the build from its start (directive 118)
to 1038.

- `scan_walks`: the scan's walk checks;
- `carve_stack`, `buf_blocks`, `vecs_1038`: the windows are the stack's, the model's buffers' blocks, the two arrays of
`Vec`s;
- `XEnd.pe`: S2's facts at `c1038` are `PE`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Win Buf Bufs carve placedOrder committedLen)
open LeanVM.Protocol.Verifier (Placement keccakOutputWords keccakInputWords)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **The scan's walk checks.** -/
theorem scan_walks : ScanWalks where
  w829 := w829P_ok
  wA n hn := wA_ok ⟨n, by omega⟩
  wM1 n hn := wM1_ok ⟨n, hn⟩
  wM1b n hn := wM1b_ok ⟨n, hn⟩
  wB n h1 hn := by
    have := wB_ok ⟨n - 1, by omega⟩
    rwa [show ((⟨n - 1, by omega⟩ : Fin 210) : Nat) + 1 = n from Nat.sub_add_cancel h1] at this
  wBR n h1 hn := by
    have := wBR_ok ⟨n - 1, by omega⟩
    rwa [show ((⟨n - 1, by omega⟩ : Fin 210) : Nat) + 1 = n from Nat.sub_add_cancel h1] at this
  wRv n h1 hn := by
    have := wRv_ok ⟨n - 1, by omega⟩
    rwa [show ((⟨n - 1, by omega⟩ : Fin 210) : Nat) + 1 = n from Nat.sub_add_cancel h1] at this
  wP n h1 hn := by
    have := wP_ok ⟨n - 1, by omega⟩
    rwa [show ((⟨n - 1, by omega⟩ : Fin 210) : Nat) + 1 = n from Nat.sub_add_cancel h1] at this

/-! ## The model's buffers -/

/-- `carve`'s windows are the stack's. -/
theorem carve_stack {qLen : Nat} : ∀ (l : List (Nat × Placement)) (wins : Array Win)
    (placed : Nat) {r : Array Win × Nat},
    carve qLen l wins placed = some r → (∀ c (hc : c < wins.size), wins[c].buf = .stack) → ∀ c (hc : c < r.1.size),
        r.1[c].buf = .stack
  | [], _, _, _, h, hw => by cases h; exact hw
  | (i, p) :: rest, wins, placed, r, h, hw => by
    obtain ⟨-, -, h'⟩ := carve_step h
    refine carve_stack rest _ _ h' fun c hc => ?_
    have hc' : c < wins.size := by rwa [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hc
    by_cases he : c = i
    · subst he
      simp only [Array.set!, Array.setIfInBounds, hc', ↓reduceDIte, Array.getElem_set_self]
    · have hget : (wins.set! i ⟨.stack, placed, 2 ^ p.variableCount⟩)[c] = wins[c] := by
        simp only [Array.set!, Array.setIfInBounds]
        split <;> simp [Array.getElem_set, Ne.symm he]
      rw [hget]
      exact hw c hc'

/-- The model's buffers' addresses in S2's ghosts. -/
def baS2 (g : Nat → BitVec 64) : BufAddrs := ⟨g 95, fun w => g (101 + w), fun v => g (137 + v)⟩

/-- **The model's buffers' blocks** are `q`'s, the output and the input blocks. -/
theorem buf_blocks (a : BuildArgs) (g : Nat → BitVec 64) :
    (baS2 g).blocks (bufs0 (g 94).toNat (stepsOf a)) = qB g :: outs a g 36 ++ ins a g 27 := by
  unfold BufAddrs.blocks bufs0 baS2 outs ins qB
  simp only [Array.size_replicate]
  refine congrArg₂ _ (congrArg₂ _ rfl (List.map_congr_left fun w hw => ?_)) (List.map_congr_left fun v hv => ?_)
  · have hw' : w < 36 := List.mem_range.mp hw
    simp [Array.getD, show w < keccakOutputWords from hw']
  · have hv' : v < 27 := List.mem_range.mp hv
    simp [Array.getD, show v < keccakInputWords from hv']

/-- No slot is written yet. -/
theorem bufs0_none (n s : Nat) : (∀ (j : Nat) (v : LeanVM.Parameters.K),
    (bufs0 n s).q[j]? ≠ some (some v)) ∧ (∀ (w j : Nat) (v : LeanVM.Parameters.K),
    ((bufs0 n s).words.getD w #[])[j]? ≠ some (some v)) ∧
    ∀ (i j : Nat) (v : LeanVM.Parameters.K), ((bufs0 n s).inputs.getD i #[])[j]? ≠ some (some v) := by
  have hr : ∀ (n j : Nat) (v : LeanVM.Parameters.K), (Array.replicate n (none : Option LeanVM.Parameters.K))[j]? ≠ some
      (some v) := fun n j v => by
    rw [Array.getElem?_replicate]
    split <;> simp
  have hg : ∀ (n s w j : Nat) (v : LeanVM.Parameters.K),
      ((Array.replicate n (Array.replicate s (none : Option LeanVM.Parameters.K))).getD w #[])[j]? ≠ some
          (some v) := fun n s w j v => by
    by_cases hw : w < n
    · rw [show (Array.replicate n (Array.replicate s (none : Option LeanVM.Parameters.K))).getD w #[] = Array.replicate
        s none by
        simp [Array.getD, hw]]
      exact hr s j v
    · rw [show (Array.replicate n (Array.replicate s (none : Option LeanVM.Parameters.K))).getD w #[] = #[]
        by simp [Array.getD, hw]]
      simp
  exact ⟨hr n, hg _ s, hg _ s⟩

/-- `c1038`'s words hold the two arrays of `Vec`s. -/
theorem c1038_words : ((List.range 36).all fun w => wordsIn c1038.S rD (24 * w) (.var 96) && wordsIn c1038.S rD
    (24 * w + 8) (.var (101 + w)) &&
      wordsIn c1038.S rD (24 * w + 16) (.var 96)) = true ∧
    ((List.range 27).all fun v => wordsIn c1038.S (rD + 1) (24 * v) (.var 96) && wordsIn c1038.S (rD + 1) (24 * v + 8)
        (.var (137 + v)) &&
      wordsIn c1038.S (rD + 1) (24 * v + 16) (.var 96)) = true := by heavy_decide

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr Ss : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64} {st
      : MachineState}
  {Stp : MachineState → Prop}

/-- **S2's facts at `c1038`** are `PE`. -/
theorem XEnd.pe (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : AtQ cold rt S σs T pool wp
    cell sc a k tb m0 c1038 (XEnd σs m0 a) g st) :
    PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data := by
  obtain ⟨⟨hB, h23, hT, h87⟩, hD, σ, hP, hbuf, ⟨hq, hsG, hbl0⟩, h165, hbl, -, wins, placed, hcv, h182, h183,
      hW⟩ := id hA.p
  obtain ⟨h93, h96, -, hlog, h100⟩ := hsG
  have hs1 : 1 ≤ stepsOf a := Nat.one_le_two_pow
  have hs61 : stepsOf a < 2 ^ 61 := Nat.pow_lt_pow_right (by decide) hlog
  have h96n : (g 96).toNat = stepsOf a := by rw [h96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hla := hP.rt.1.2.1
  have hqa : ∀ j ∈ [95, 98, 99], g j ≠ 0 ∧ (g j).toNat % 8 = 0 := by
    have ha : ∀ {x : BitVec 64 × Nat}, x ∈ LU a g 27 → 8 ≤ x.2 → x.1 ≠ 0 ∧ x.1.toNat % 8 = 0 := fun hx h8 ↦ by
      have hb := hbl0.1 _ hx (by omega)
      exact ⟨(hla.2.2 _ hb.1.1.1).2.2.1, hb.2.2 h8⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · by_cases h0 : g 94 = 0
      · rw [hq.2 h0]
        decide
      · have hp : 0 < (g 94).toNat := Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq hz)
        exact ha (x := qB g) (by simp [LU, LO, L1]) (by show 8 ≤ 8 * (g 94).toNat; omega)
    · exact ha (x := (g 98, 864)) (by simp [LU, LO, L1]) (Nat.le_of_ble_eq_true rfl)
    · exact ha (x := (g 99, 648)) (by simp [LU]) (Nat.le_of_ble_eq_true rfl)
  have hst : ∀ c (hc : c < wins.size), wins[c].buf = .stack :=
    carve_stack _ _ _ hcv fun c hc => by simp [initW, Win.empty]
  have r1 : (c1038.envAt k g st.data).regions[rD]? = some (g 98, 864) := by
    show (c1038.regions g)[rD]? = _
    rw [Cut.regions_get, c1038_rsB]
    rfl
  have r2 : (c1038.envAt k g st.data).regions[rD + 1]? = some (g 99, 648) := by
    show (c1038.regions g)[rD + 1]? = _
    rw [Cut.regions_get, c1038_rsB]
    rfl
  -- a `Vec` of the arrays
  have vec : ∀ {r : Nat} {b p : BitVec 64} {n o j : Nat}, (c1038.envAt k g st.data).regions[r]? = some (b,
      n) → o + 24 ≤ n →
      wordsIn c1038.S r o (.var 96) = true → wordsIn c1038.S r (o + 8) (.var j) = true → wordsIn c1038.S r (o + 16)
          (.var 96) = true →
      Blk σs m0 (gbOf g) (g j, 8 * stepsOf a) σ st.data → VecX st.data.dmem (off b o) (g j)
          (stepsOf a) := fun {r b p n o j} hr ho h1 h2 h3 hb => by
    have e : ∀ t, off (off b o) t = off b (o + t) := fun t => off_off b o t
    refine ⟨⟨stepsOf a, usize_of_words hA.m h1 hr (by omega) h96n, ?_, ?_, Nat.le_refl _, by omega, ?_,
        hb.2.2 (by show 8 ≤ 8 * stepsOf a; omega)⟩,
      usize_of_words hA.m h1 hr (by omega) h96n⟩
    · rw [e]
      exact usize_of_words hA.m h2 hr (by omega) rfl
    · rw [e]
      exact usize_of_words hA.m h3 hr (by omega) h96n
    · exact (hla.2.2 _ hb.1.1.1).2.2.1
  have hmO : ∀ w < 36, (g (101 + w), 8 * stepsOf a) ∈ LU a g 27 := fun w hw => by
    unfold LU LO outs
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w,
        List.mem_range.mpr hw, rfl⟩)))
  have hmI : ∀ v < 27, (g (137 + v), 8 * stepsOf a) ∈ LU a g 27 := fun v hv => by
    unfold LU ins
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  -- the blocks
  have hperm : ((g 98, 864) :: (g 99, 648) :: (g 173, 16 * nCols) :: (baS2 g).blocks (bufs0 (g 94).toNat
      (stepsOf a))).Perm
      (LU a g 27 ++ [(g 173, 3360)]) := by
    rw [buf_blocks]
    unfold LU LO L1
    rw [List.perm_iff_count]
    intro y
    simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append, List.nil_append,
        show 16 * nCols = 3360 from rfl]
    omega
  have hsym : ∀ {x y : BitVec 64 × Nat}, BlockApart x y → BlockApart y x := fun h q h1 h2 => h q h2 h1
  refine ⟨⟨hB, h23, hT, h87, h165, ⟨h96, hs61⟩, h93, hq.1.committed h hB, hD, h100, hqa⟩, wins, placed, ?_, h182, ?_,
      σ, baS2 g, hP, ⟨rfl, fun w hw => ?_, fun v hv => ?_,
    fun x hx hp => ?_, List.pairwise_cons.mpr ⟨fun x hx => ?_, ?_⟩, ⟨hW.1, fun c hc => ⟨(hW.2 c hc).1, fun hn => ?_⟩⟩,
    ⟨fun j v h0 => absurd h0 ((bufs0_none _ _).1 j v), fun w j v h0 => absurd h0 ((bufs0_none _ _).2.1 w j v),
      fun i j v h0 => absurd h0 ((bufs0_none _ _).2.2 i j v)⟩⟩⟩
  · show carve (g 94).toNat (placedOrder a.layout.placements)
      (Array.replicate a.layout.placements.length Win.empty) 0 = _
    rw [h.nPlacements]
    exact hcv
  · rw [h183, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (g 94).isLt)]
  · have hw' : w < 36 := hw
    have := List.all_eq_true.mp c1038_words.1 w (List.mem_range.mpr hw')
    simp only [Bool.and_eq_true] at this
    exact vec (p := g 98) r1 (by omega) this.1.1 this.1.2 this.2 (hbl0.1 _ (hmO w hw')
        (by show 0 < 8 * stepsOf a; omega))
  · have hv' : v < 27 := hv
    have := List.all_eq_true.mp c1038_words.2 v (List.mem_range.mpr hv')
    simp only [Bool.and_eq_true] at this
    exact vec (p := g 99) r2 (by omega) this.1.1 this.1.2 this.2 (hbl0.1 _ (hmI v hv')
        (by show 0 < 8 * stepsOf a; omega))
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hbuf.elim (fun h0 => by unfold gbOf at hp; rw [h0] at hp; simp at hp) id
    · exact (hbl.1 x (hperm.mem_iff.mp hx) hp).1.1
  · intro q h1 h2
    have hpos : 0 < x.2 := by
      obtain ⟨j, hj, -⟩ := inRange_eq h2
      omega
    exact (hbl.1 x (hperm.mem_iff.mp hx) hpos).2.1 q h2 h1
  · exact (hperm.pairwise_iff hsym).mpr hbl.2
  · have := (hW.2 c hc).2 hn
    rw [hst c hc] at this ⊢
    exact this

/-- **`split_stack` from its allocations' end (`c829`) to `c1038`** (the pad tail's dispatch), or a stop, with the
scan's leg `hleg` and the windows' allocation `hwl`, from a run `hall` to `c829`. -/
theorem s2_runL (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr)
    (hsort : SortS Stp rt Ss) (hleg : ALeg Stp cold rt S σs T pool wp cell tb sc m0 a k)
    (hwl : WLeg Stp cold rt S σs T pool wp cell tb sc m0 a k)
    (hall : Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st) :
    Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st := by
  have hS8 : 8 ≤ S := by omega
  -- the placements' part, from the allocations' end
  have fin : ∀ {g st}, AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g st →
      Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
        (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st := fun hA =>
    ev_then (wins_endL hp h hS8 hSr hwl hfree hA) fun s ⟨g, hE⟩ => .done _ (.inl ⟨g, by
      have hpe := XEnd.pe h hE
      obtain ⟨⟨hB, -, -, h87⟩, -, σ, -, -, -, h165, -⟩ := id hE.p
      refine { hE.toP (fun r b n hr hn i hi => ?_) with p := hpe }
      rcases (show r < rD ∨ rD ≤ r by omega) with hlt | hge
      · exact rsD_mem hE (rest := (rsS2 true true).drop rD ++ rsWin) (by rw [c1038_rsB]; exact rsB_eq rsWin) rfl
          ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 hlt hr hi
      · rcases (show r = rD ∨ r = rD + 1 ∨ r = rD + 2 ∨ r = rD + 3 ∨ rD + 4 ≤ r by omega) with rfl | rfl | rfl | rfl |
          hr4
        · exact absurd (by decide) hn
        · exact absurd (by decide) hn
        · rw [Cut.regions_get, c1038_rsB, show (rsB rsWin)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq,
            h165] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), inR _ hi⟩
        · exact absurd (by decide) hn
        · rw [Cut.regions_get, List.getElem?_eq_none (by show (rsB rsWin).length ≤ r; exact hr4)] at hr
          cases hr⟩)
  exact ev_then hall fun s ⟨g, hE⟩ => by
      have hQ := hE.toQ h hS8 fun σ hx r hr b n hrb => by
        have hv := (X829.blks (env := c829.envAt k g s.data) hx).1
        rcases (show r = rD ∨ r = rD + 1 from (by decide : ∀ r ∈ c829.born, r = rD ∨ r = rD + 1) r hr) with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrb.symm.trans rfl : some (b, n) = some (g 98, 864)))
          exact (hv.1 rfl).1.1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrb.symm.trans rfl : some (b, n) = some (g 99, 648)))
          exact (hv.2 rfl).1.1
      refine (scan_runL (Stp := Stp) hp h hS8 hSr hres scan_walks hleg (at2_c829P hQ (start_g41 h hE.p.1.1))).bind
        fun s1 h1 => ?_
      rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ | h1
      · exact ev_then (sort_run hp h hS8 hSs hsort h1) fun _ ⟨_, h2⟩ => fin h2
      · exact fin h1
      · exact .done _ (.inr h1)

/-- **`split_stack` from `c339` to `c1038`** (the pad tail's dispatch), or a stop. -/
theorem s2_run [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (hal : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr)
    (hsort : SortS Stp rt Ss)
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339 (PFAt cold rt S σs T pool wp cell sc a k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st := by
  have hS8 : 8 ≤ S := by omega
  have hA0 : AtP cold rt S σs T pool wp cell sc a k tb m0 c339 (fun _ _ _ => True) g st :=
      { hA with p := PA.of_front hA.p }
  have from574 : ∀ {g st}, AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (QAt σs m0) g st →
      Eventually (step1 Host.exe) (fun e =>
        (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g e) ∨ Stp e) st := fun hA =>
    c574_run hp h hS8 hSr hmal { hA with p := hA.p.imp fun _ hx => X574.of_qAt hx }
  refine s2_runL hp h hSr hSs hfree hres hsort (aleg hp h hS8 hSr hmal scan_walks) (wleg hp h hS8 hSr hal)
    ((c339_step (Stp := Stp) hp h hSr hmal hA0).bind fun s hs => ?_)
  rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩ | hs
  · exact ev_then (c534_step hp h hS8 hs) fun _ ⟨_, h1⟩ => from574 h1
  · exact from574 hs
  · exact .done _ (.inr hs)

/-- **The build from its start (118) to `c1038`, or to `g_powers`' publication (230)**, or a stop, for a pool that is
ready or not set up. The publication is reached only with two threads or more and more than `4096` words. -/
theorem open_1038 [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hal : RustAllocSpec rt
    Sr)
    (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss) :
    Eventually (step1 Host.exe) (fun e => ((∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
      2 ≤ threadsOf cold T ∧ ∃ g, 4096 < a.run.span ∧ AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
        (PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
            Stp e) ⟨m0, Host.addrOf (k + 118)⟩ :=
  (front_open (Stp := Stp) hp h hSr hmal htls hplt).bind fun s hs => by
    rcases hs with (⟨_, hA⟩ | hs) | hs
    · exact (s2_run hp h hSr hSs hmal hal hfree hres hsort hA.wide339).mono fun _ hx => hx.imp_left .inl
    · exact .done _ (.inl (.inr hs))
    · exact .done _ (.inr hs)

/-- **The build from its start (directive 118) to `c1038`**, or a stop: `g_powers`' dispatch, for each thread count,
and `split_stack`. -/
theorem build_1038 [StopOk Stp a] {kt : Nat} (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPreAt .none rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr)
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") {Sd : Nat}
        (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hal : RustAllocSpec rt Sr)
        (hfree : FreeSpec rt Sr)
    (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss) :
    Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PE rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) ⟨m0, Host.addrOf (k + 118)⟩
        :=
  ev_then (front_run hp hpT h hSr hmal htls hplt hd h40 hSd hbud) fun _ ⟨_,
      hA⟩ => s2_run hp h hSr hSs hmal hal hfree hres hsort hA

end

end

#guard_axioms ProverAsm.Layout.X64.Build.s2_run
#guard_axioms ProverAsm.Layout.X64.Build.open_1038
#guard_axioms ProverAsm.Layout.X64.Build.build_1038

end ProverAsm.Layout.X64.Build
