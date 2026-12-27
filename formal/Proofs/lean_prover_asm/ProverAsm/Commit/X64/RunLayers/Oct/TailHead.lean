module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailInv
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailCuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the tail's head (`c367`)

`w367s`'s and `w367n`'s leaves, `r = n - c` lanes left, each checked by one Boolean (`hdLive`): with `r = 0` the
group's end `c287`; with `r < 4` the `memcpy` of row `0`'s first half into the frame's buffer, on to `cL s 0`; with
`r ≥ 4` the first whole load, `cWh`. Every other leaf is a panic or another count's path, refuted by the readings `tB`
(`unreached`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- `8 min(r, 4)`, the bytes of row `0`'s first half `memcpy` copies. -/
def lenS : Sym := .bin .shl .W32 minR (.lit 3)

/-- **The leaves of the tail's head** handled: the group's end (`r = 0`), the first whole load (`r ≥ 4`), or the
`memcpy` of row `0`'s first half (`r < 4`). -/
def hdLive (s : Bool) (lf : Leaf) : Bool :=
  (lf.stop == .at (c287 s).i && Dead0 s [1, 2, 3, 4, 5, 6, 7] lf.conds &&
    edgeOkF 18 σEnd (c367 s) (c287 s) 14 lf.S frL &&
    (frD ++ frL).all (covered σEnd [] (c367 s) (c287 s))) ||
  (lf.stop == .at (cWh s).i && Dead0 s [0, 1, 2, 3] lf.conds &&
    edgeOkF 18 (σWh s) (c367 s) (cWh s) 14 lf.S frL &&
    (frD ++ frL).all (covered (σWh s) [] (c367 s) (cWh s))) ||
  (lf.stop == .call "memcpy" (cL s 0).i && Dead0 s [0, 4, 5, 6, 7] lf.conds &&
    callOk2 σ367 [] [] (c367 s) (cL s 0) 14 lf.S frL bufL [] &&
    (frD ++ frL ++ bufL).all (covered σ367 (exOf [] []) (c367 s) (cL s 0)) &&
    lf.S.reg .rsp == some (.ptr 4 0) && lf.S.reg .rdi == some (.ptr 4 40) &&
    lf.S.reg .rsi == some (a8 (rowV s 0)) && lf.S.reg .rdx == some lenS &&
    (List.range 4).all fun t => (List.range 8).all fun u =>
      findWrite 4 (40 + 8 * t + u) lf.S.mem == some (.lit 0, u))

sym_walk w367s := run code (jumpTable code) (cutsFor (c367 true).ret) (c367 true).i (c367 true).S
sym_walk w367n := run code (jumpTable code) (cutsFor (c367 false).ret) (c367 false).i (c367 false).S

theorem k367s : ((run code (jumpTable code) (cutsFor (c367 true).ret) (c367 true).i (c367 true).S).getD []).all
    (fun lf => retB (c367 true) lf.stop && (Dead0 true (List.range 8) lf.conds || hdLive true lf)) = true := by
  rw [w367s]
  heavy_decide
theorem k367n : ((run code (jumpTable code) (cutsFor (c367 false).ret) (c367 false).i (c367 false).S).getD []).all
    (fun lf => retB (c367 false) lf.stop && (Dead0 false (List.range 8) lf.conds || hdLive false lf)) = true := by
  rw [w367n]
  heavy_decide

/-- The tail's ghosts, read for every count. -/
theorem rd367 (s : Bool) :
    (List.range 8).all (fun r => readsOk (tB s r) (tA s r) (nzOf s) σ367 tD) = true := by
  cases s <;> decide +kernel
theorem rdWh (s : Bool) :
    (List.range 8).all (fun r => readsOk (tB s r) (tA s r) (nzOf s) (σWh s) tD) = true := by
  cases s <;> decide +kernel

/-- `memcpy`'s length: `8 r` with `r < 4`. -/
theorem len367 (s : Bool) : ∀ r ∈ [1, 2, 3], affS (tB s r) (nzOf s) lenS = some (false, 8 * r) := by
  cases s <;> decide +kernel

/-- The keys of the head's edges: the chunks', the tail's. -/
theorem σ367_keys : ∀ q ∈ σ367, 110 ≤ q.1 := by decide +kernel
theorem σWh_keys (s : Bool) : ∀ q ∈ σWh s, 94 ≤ q.1 := by cases s <;> decide +kernel

/-- The rows' first halves at lane `c`. -/
theorem svWh (s : Bool) : ∀ j < 8, sv (σWh s) (94 + j) = a8 (60 + j) := by
  cases s <;> decide +kernel
theorem svWh_src : ∀ j < 8, sv (σWh true) (102 + j) = a8 (rowV true j) := by
  decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}
  {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The cuts `c367`'s walk reaches, below the measure `M`. -/
def After367 (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (M : Nat)
    (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g st ∧ μ a g (Wo a - 2) < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (cWh s) (PWh S a m0 s) g st ∧ μT 16 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (cL s 0) (PL S a m0 s 0) g st ∧ μT 17 a g < M)

/-- **The tail's facts under a head's edge** `σ`, which sets the tail's ghosts and the chunks'. -/
theorem tailG_367 (h : OctPre S a m0) {s : Bool} {E : Env} {g : Nat → BitVec 64} {d : MachineData}
    (hE : E.vars = g) {i c : Nat} (hP : PS S a m0 g d) (hi : i < a.e) (hc : c ≤ a.n)
    (hnc : a.n < c + 8) (hL : LaneG a g s i c) (hv : Reads (tB s (a.n - c)) c g)
    {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 94 ≤ q.1)
    (hrd : readsOk (tB s (a.n - c)) (tA s (a.n - c)) (nzOf s) σ tD = true) {d' : MachineData}
    (hb : OctBase S a m0 d') : TailG S a m0 s (gOf σ E) d' i c := by
  have hnz := hL.nz h hP hi
  have hkeep : ∀ j < 94, gOf σ E j = g j := fun j hj => (gOf_below hj hk).trans (congrFun hE j)
  subst hE
  exact ⟨hP.of_low (fun j hj => hkeep j (by omega)) hb, hi, hc, hnc, hL.of_low hkeep,
    reads_gOf (fun _ _ h => tA_dom h) hrd hv (nzOf_ok hnz) (tail_c32 h hi hc)⟩

/-- **The tail's head**: the group's end, or the loads by `memcpy` (`r < 4`) or whole (`r ≥ 4`). -/
theorem c367_run (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c367 s) (P367 S a m0 s) g st) {cs : List Nat} {lv : List Leaf}
    (hw : run code (jumpTable code) cs (c367 s).i (c367 s).S = some lv)
    (hchk : lv.all (fun lf => retB (c367 s) lf.stop &&
      (Dead0 s (List.range 8) lf.conds || hdLive s lf)) = true) :
    Eventually tr (After367 k S a m0 s (μLane 15 a g)) st := by
  obtain ⟨hP, i, hi, c, hcn, hnc, hL, hrows⟩ := hA.p
  have hb0 : OctBase S a m0 st.data := hP.1.1.1.1.1.1
  have hG : G11 a m0 g := hP.1.1.1.1.1.2
  have h47 : g 47 = BitVec.ofNat 64 a.n := hP.2.2.1
  have h76 : g 76 = BitVec.ofNat 64 c := hL.2.2.1
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hc32 := tail_c32 h hi hcn
  obtain ⟨hR, hnout, hR4⟩ := regs14 h hS (show (c367 s).rs = rs14 from rfl) hA hG
  let E := (c367 s).envAt k g st.data
  have hscr := frames_scr (R := R14 a m0) (E := E) h hS rfl rfl hR (lim := frL) (by decide)
  have hdir : ∀ x, InLim E (c367 s).dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inr (frames_scr (R := R14 a m0) (E := E) h hS rfl rfl hR (lim := frD) (by decide) x hx)
  have hr8 : a.n - c < 8 := by omega
  have hv : Reads (tB s (a.n - c)) c g := reads_tB hr8 (by rw [h47]; congr 1; omega) h76
    fun hs => by subst hs; exact hL.zero
  have hnz := nzOf_ok (E := E) (hL.nz h hP hi)
  refine At2.walkT C.lift hp hA
    (in14A C h hS hA rfl hG (show ∀ r < 14, r ≠ 0 → r ≠ 4 → r ∈ (c367 s).ro from roB_lo)) hw
    (dead := fun lf => Dead0 s (List.range 8) lf.conds) hchk
    (fun lf _ hdd => unreached (A := tB s) hdd (List.mem_range.mpr hr8) hv hnz hc32)
    fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  have hnot : ∀ {R' : List Nat}, Dead0 s R' lf.conds = true → a.n - c ∉ R' :=
    fun hdd hr' => unreached (A := tB s) hdd hr' hv hnz hc32 hcs
  unfold hdLive at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] at hl
  rcases hl with (⟨hst, hdd, hok, hcov⟩ | ⟨hst, hdd, hok, hcov⟩) |
    ⟨hst, hdd, hok, hcov, hrsp, hrdi, hrsi, hrdx, hz⟩
  · -- the group's end: `r = 0`
    rw [hst] at hpc
    have hr := hnot hdd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain rfl : c = a.n := by omega
    obtain ⟨g', hA', e57⟩ := tail_287 h hS hA hP hL hi hm hpc hok (fun x hx => .inr (hscr x hx))
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx))
      (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows)
    refine .done _ (.inl ⟨g', hA', ?_⟩)
    unfold μLane
    rw [h76, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw]
    exact μ_same e57 (by unfold Wo; omega) (by unfold Wo; omega)
  · -- `r ≥ 4`: the first whole load
    rw [hst] at hpc
    have hr := hnot hdd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    have h4 : c + 4 ≤ a.n := by omega
    have hlow : ∀ j < 94, gOf (σWh s) E j = g j := fun j hj => gOf_below hj (σWh_keys s)
    have hch : ChunkG a (gOf (σWh s) E) i c := fun j hj => by
      show (sv (σWh s) (94 + j)).eval E = _
      rw [svWh s j hj]
      exact a8_eval (hL.2.1 j hj) h76
    have hsrc : s = true → SrcG a (gOf (σWh s) E) i c := fun hs1 => by
      subst hs1
      obtain ⟨p, len, hs, -⟩ := hL.src_some
      refine ⟨p, len, hs, fun j hj => ?_⟩
      show (sv (σWh true) (102 + j)).eval E = _
      rw [svWh_src j hj]
      refine a8_eval ((rowV_eq hL hj).trans ?_) h76
      unfold inRow
      rw [hs]
    obtain ⟨g'', hA'', e57⟩ := At2.split' (to_lp h hS hA hb0 hG hm hpc hok
      (Q := fun g' d => PWh S a m0 s g' d ∧ g' 57 = g 57) (X := ldX s) (Y := ldY s)
      (fun x hx => .inr (hscr x hx))
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx))
      rfl rfl rfl (fun j hj => hlow j (by omega)) fun hb' hR' =>
        ⟨fresh_ld h hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl hR' rfl rfl hi h4 hch hsrc,
          al_ld rfl (hL.of_low hlow) id hch hsrc,
          ⟨⟨i, c, tailG_367 h rfl hP hi hcn hnc hL hv (σWh_keys s)
              (List.all_eq_true.mp (rdWh s) _ (List.mem_range.mpr hr8)) hb',
            h4, hch, hsrc, rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows⟩,
          hlow 57 (by omega)⟩⟩)
    exact .done _ (.inr (.inl ⟨g'', hA'', μT_lt e57 h76 hnw hcn (by decide)⟩))
  · -- `r < 4`: the `memcpy` of row `0`'s first half
    rw [hst] at hpc
    have hr := hnot hdd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    have hr3 : 0 < a.n - c ∧ a.n - c < 4 := by omega
    have hrR : a.n - c ∈ [1, 2, 3] := by simp; omega
    have hlow : ∀ d2 : MachineData, ∀ j < 110, gC σ367 [] [] E d2 j = g j := fun d2 j hj =>
      show gOf σ367 E j = g j from gOf_below hj σ367_keys
    have hzw : ∀ t < 4, ∀ u < 8, findWrite 4 (40 + 8 * t + u) lf.S.mem = some (.lit 0, u) :=
      fun t ht u hu => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hz t (List.mem_range.mpr ht)) u
        (List.mem_range.mpr hu))
    refine (ld_call (shape := OctArgs.shape) (src := OctArgs.src) C hmc (by omega) h hS
      (bo := 40) (by decide) hA hb0 hR4 hnout hdir hm hpc
      rfl hok hscr (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx))
      (fun d2 hb2 _ => b14_facts h hS hA rfl rfl rfl (fun j hj => hlow d2 j (by omega)) hG hb2)
      hrsp hrdi hrsi hrdx hzw
      (Q := fun g' d => PL S a m0 s 0 g' d ∧ g' 57 = g 57)
      (j := 0) (l := c) (r := a.n - c) hi (by simp) hrows le_rfl hr3.1 (by omega) (by simp; omega)
      (a8_eval (rowV_eq hL (j := 0) (by decide)) h76)
      ((aff_eval hv hnz hc32 (len367 s _ hrR)).trans (by simp [Aff.val]))
      fun d2 hb2 hrows2 hbuf => ⟨⟨i, c, tailG_367 h rfl hP hi hcn hnc hL hv
        (fun q hq => Nat.le_trans (by decide) (σ367_keys q hq))
        (List.all_eq_true.mp (rd367 s) _ (List.mem_range.mpr hr8)) hb2,
        fun _ => ⟨by omega, by omega⟩, fun h1 => absurd h1 (by decide), hrows2,
        fun e he => by simp [halfL] at he,
        fun t ht htn => by
          simp only [Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.zero_div] at htn ⊢
          exact hbuf t (by omega)⟩, hlow d2 57 (by omega)⟩).monoR
      fun st2 hs2 => .inr (.inr (by
        obtain ⟨g'', hA'', e57⟩ := At2.split' hs2
        exact ⟨g'', hA'', μT_lt e57 h76 hnw hcn (by decide)⟩))

/-- **The tail's head** (`c367`). -/
theorem c367_step (C : OConf tr Rd Wr S a m0)
    (hp : Placed code k) {Sm : Nat} (hmc : McR tr Rd Wr Sm) (hSm : Sm + 1600 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c367 s) (P367 S a m0 s) g st) :
    Eventually tr (After367 k S a m0 s (μLane 15 a g)) st := by
  cases s with
  | true =>
    have hc := k367s
    rw [w367s, Option.getD_some] at hc
    exact c367_run C hp hmc hSm h hS hA w367s hc
  | false =>
    have hc := k367n
    rw [w367n, Option.getD_some] at hc
    exact c367_run C hp hmc hSm h hS hA w367n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
