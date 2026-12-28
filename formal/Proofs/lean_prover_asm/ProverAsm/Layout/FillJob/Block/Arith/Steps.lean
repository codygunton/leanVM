module

public import ProverAsm.Layout.FillJob.Block.Arith.Sites

/-!
# `Arith`'s block closure: past the `Once` word, and site 9

- `cC_step`: past the `Once` word at site `s`, a panic for an index out of bounds, `TABLES[0][x]`'s load or past
  `clmul`'s call (`Block.c_step`);
- `rowS_eval`: the fifteen values site 9's walks store are the row's (`arithRow`);
- `s9_step`, `gC9_step`, `rC9_step`, `loC9_step`: from site 9's value, the row's stores, then the end or the next
  row's head (`Block.row_end`).
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (runRows arithRow)

@[expose] public section

/-- **The row's stored values** at site 9, its value `v`: the row's (`arithRow`), column by column. -/
theorem rowS_eval [Kraken.Labels] {isXor : Bool} {B : Blk} {j : Nat} {g : Nat → BitVec 64} {d : MachineData}
    {E : Env} (hE : E.vars = g) (hT : TF isXor B j 9 g d) {v : Sym}
    (hv : v.eval E = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j 9))) {c : Nat}
    (hc : c < (shape isXor).kind.nCommittedColumns) :
    ((rowS v).getD c (.lit 0)).eval E = kWord ((arithRow (B.a.ctx (.arith isXor)) (row isXor B j)).getD c 0) := by
  have hc' : c < 15 := by cases isXor <;> exact hc
  obtain ⟨-, -, -, -, -, -, -, g70, g71, g72, g73, g74, g75, hvals, -⟩ := hT
  have hs : ∀ s, 1 ≤ s → s ≤ 8 → E.vars (valG s) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s)) :=
    fun s h1 h8 => by rw [hE]; exact hvals s (by omega) h1
  rw [arithRow_eq]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 1 (by decide) (by decide)
  · exact hs 2 (by decide) (by decide)
  · exact hs 3 (by decide) (by decide)
  · exact hs 4 (by decide) (by decide)
  · exact hs 5 (by decide) (by decide)
  · show E.vars 70 = _; rw [hE]; exact g70
  · show E.vars 71 = _; rw [hE]; exact g71
  · show E.vars 72 = _; rw [hE]; exact g72
  · show E.vars 73 = _; rw [hE]; exact g73
  · show E.vars 74 = _; rw [hE]; exact g74
  · show E.vars 75 = _; rw [hE]; exact g75
  · exact hs 6 (by decide) (by decide)
  · exact hs 7 (by decide) (by decide)
  · exact hs 8 (by decide) (by decide)
  · exact hv

/-- **The buffer after row `j`.** -/
theorem bufAt_succ {isXor : Bool} {B : Blk} (j : Nat) :
    B.bufAt (shape isXor) (j + 1) = ProverAsm.Model.Witness.Tables.setRow (B.bufAt (shape isXor) j) j
      (arithRow (B.a.ctx (.arith isXor)) (row isXor B j)) := by
  exact colsBlock_succ (fun x => arithRow (B.a.ctx (.arith isXor)) ((rowsOf isXor B.a).getD x default)) B.start j
    (padBuf (.arith isXor))

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool} {g : Nat → BitVec 64} {st : MachineState}

/-- **From past the `Once` word, at each site.** -/
theorem cC_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : B.Clmul (shape isXor) Sc)
    (hSc : Sc + 8 ≤ B.S) {s : Nat} (h1 : 1 ≤ s) (h9 : s ≤ 9)
    (hA : At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) (cC s)
      (AtSite (shape isXor) (sites isXor) B s 1) g st) :
    Eventually (B.tr (shape isXor)) (fun st' => AtStop st' ∨ ∃ g',
      (At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) (loC s)
        (AtSite (shape isXor) (sites isXor) B s 4) g' st' ∨
      At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) (rC s)
        (AtSite (shape isXor) (sites isXor) B s 3) g' st') ∧ g' 26 = g 26) st := by
  rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC1 wC1_edges (by rw [frameOk_eq]; exact wC1_frame) wC1_stops wC1_call.1 wC1_call.2
      (by show (svKeep σC1_1 (rowKeep ++ 40 :: tfKeep) && svIs σC1_1 [(50, idxS 1)] &&
        svKeep σC1_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC2 wC2_edges (by rw [frameOk_eq]; exact wC2_frame) wC2_stops wC2_call.1 wC2_call.2
      (by show (svKeep σC2_1 (rowKeep ++ 40 :: tfKeep) && svIs σC2_1 [(50, idxS 2)] &&
        svKeep σC2_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC3 wC3_edges (by rw [frameOk_eq]; exact wC3_frame) wC3_stops wC3_call.1 wC3_call.2
      (by show (svKeep σC3_1 (rowKeep ++ 40 :: tfKeep) && svIs σC3_1 [(50, idxS 3)] &&
        svKeep σC3_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC4 wC4_edges (by rw [frameOk_eq]; exact wC4_frame) wC4_stops wC4_call.1 wC4_call.2
      (by show (svKeep σC4_1 (rowKeep ++ 40 :: tfKeep) && svIs σC4_1 [(50, idxS 4)] &&
        svKeep σC4_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC5 wC5_edges (by rw [frameOk_eq]; exact wC5_frame) wC5_stops wC5_call.1 wC5_call.2
      (by show (svKeep σC5_1 (rowKeep ++ 40 :: tfKeep) && svIs σC5_1 [(50, idxS 5)] &&
        svKeep σC5_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC6 wC6_edges (by rw [frameOk_eq]; exact wC6_frame) wC6_stops wC6_call.1 wC6_call.2
      (by show (svKeep σC6_1 (rowKeep ++ 40 :: tfKeep) && svIs σC6_1 [(50, idxS 6)] &&
        svKeep σC6_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC7 wC7_edges (by rw [frameOk_eq]; exact wC7_frame) wC7_stops wC7_call.1 wC7_call.2
      (by show (svKeep σC7_1 (rowKeep ++ 40 :: tfKeep) && svIs σC7_1 [(50, idxS 7)] &&
        svKeep σC7_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC8 wC8_edges (by rw [frameOk_eq]; exact wC8_frame) wC8_stops wC8_call.1 wC8_call.2
      (by show (svKeep σC8_1 (rowKeep ++ 40 :: tfKeep) && svIs σC8_1 [(50, idxS 8)] &&
        svKeep σC8_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA
  · exact c_step (arithIx isXor) hp hpre hS8 hcl hSc h1 (cC_cut isXor _) (loC_cut isXor _) (rC_cut isXor _) rfl
      tfKeep_45 (stop_site hp (by decide)) wC9 wC9_edges (by rw [frameOk_eq]; exact wC9_frame) wC9_stops wC9_call.1 wC9_call.2
      (by show (svKeep σC9_1 (rowKeep ++ 40 :: tfKeep) && svIs σC9_1 [(50, idxS 9)] &&
        svKeep σC9_4 (rowKeep ++ tfKeep)) = true; decide +kernel) hA

/-- The end or the next row's head, from a row of `g`. -/
abbrev RowNext (isXor : Bool) (B : Blk) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Block.RowNext (shape isXor) B k FillJobArith.arithTl loopC g st'

/-- **From site 9's value** `v`: the row's stores, then the end or the next row's head. -/
theorem s9_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {A : Cut2}
    (hc : (shape isXor).IsCut A = true) {ph : Nat} {v : Sym} {cs : List Nat} {S0 : SState} {σ : List (Nat × Sym)}
    (hA : At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) A
      (AtSite (shape isXor) (sites isXor) B 9 ph) g st)
    (hv : ∀ j, Gh (shape isXor) B g → Com (shape isXor) B st.data → TF isXor B j 9 g st.data →
      PhaseF B (xOf isXor B j 9) (9 == 9) ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j 9)))
    (hw : run code (jumpTable code) cs A.i A.S = some
      [⟨[(endS, true)], S0, .at FillJobArith.arithTl⟩, ⟨[(endS, false)], S0, .at loopC.i⟩])
    (he : edgeOk2 σ A loopC 6 S0 dirtyAll = true) (hf : frameOk1 false S0 = true)
    (hst : storesOk S0.mem 0 352 (.var 26) (rowS v) = true) (hrsp : S0.reg .rsp = some (.ptr 0 8))
    (hk : svKeep σ [17, 18, 19, 20, 21, 22, 27, 36] = true)
    (his : svIs σ [(26, .bin .add .W64 (.var 26) (.lit 1)),
      (24, chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)))] = true) :
    Eventually (B.tr (shape isXor)) (RowNext isXor B k g) st := by
  obtain ⟨hgh, hcom, j, hrow, hT, hph⟩ := hA.p
  have hrows := rowsAt_reads (isXor := isXor) hpre.2.1
  have hsz : fillRows (shape isXor).kind B.a.trace ≤ (rowsOf isXor B.a).size := by cases isXor <;> exact le_rfl
  have hl : (rowS v).length = (shape isXor).kind.nCommittedColumns := by cases isXor <;> rfl
  have hf' : (shape isXor).frameOk false S0 = true := by rw [frameOk_eq]; exact hf
  exact row_end hp hpre hS8 hrows hsz hc (loop_cut isXor) hA
    (Q := fun j => TF isXor B j 9 g st.data ∧
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j 9)))
    ⟨hgh, hcom, j, hrow, hT, hv j hgh hcom hT hph⟩ (fun j => bufAt_succ j)
    (fun _ hQ _ hc => rowS_eval rfl hQ.1 hQ.2 hc) hw he hf' hl hst hrsp hk rfl his

/-- **From `gpow[x]`'s load at site 9.** -/
theorem gC9_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) (gC 9)
      (AtSite (shape isXor) (sites isXor) B 9 0) g st) :
    Eventually (B.tr (shape isXor)) (RowNext isXor B k g) st :=
  s9_step hp hpre hS8 (gC_cut isXor 9).1 hA
    (fun _ _ _ hT hph => gC_val (gC_cut isXor 9) hA hph (idxS_eval _ (by decide) hT rfl))
    wG9 wG9_edges wG9_frame wG9_stores.1 wG9_stores.2 (by decide +kernel) (by decide +kernel)

/-- **From after `clmul` at site 9.** -/
theorem rC9_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) (rC 9)
      (AtSite (shape isXor) (sites isXor) B 9 3) g st) :
    Eventually (B.tr (shape isXor)) (RowNext isXor B k g) st :=
  s9_step hp hpre hS8 (rC_cut isXor 9).1 hA (fun _ _ _ _ hph => rC_val (sh := shape isXor) hph _ rfl rfl)
    wR9 wR9_edges wR9_frame wR9_stores.1 wR9_stores.2 (by decide +kernel) (by decide +kernel)

/-- **From `TABLES[0][x]`'s load at site 9.** -/
theorem loC9_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (B.Out (shape isXor)) (fun _ _ => False) (loC 9)
      (AtSite (shape isXor) (sites isXor) B 9 4) g st) :
    Eventually (B.tr (shape isXor)) (RowNext isXor B k g) st :=
  s9_step hp hpre hS8 (loC_cut isXor 9).1 hA
    (fun _ hgh hcom _ hph => loC_val hpre hS8 (loC_cut isXor 9) hA hgh.2.2.2.2 hcom hph)
    wLo9 wLo9_edges wLo9_frame wLo9_stores.1 wLo9_stores.2 (by decide +kernel) (by decide +kernel)

end

end

end ProverAsm.Layout.FillJob.Block.Arith
