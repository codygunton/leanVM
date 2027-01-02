import ProverAsm.Bus.X64.Balance.Stages
import ProverAsm.Bus.X64.Balance.Bounded
import ProverAsm.Model.OrchA.BusFollows
import ProverAsm.Model.OrchA.Table
import ProverAsm.Contract.Bus.TableInputs
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Heavy

/-!
# The values of the six table inputs

What the code from the bus to the table sumcheck computes, as facts on the specification's values, for an honest run.

- `point_length`: the bus's point has a coordinate for each level of the product trees. `heights_le`: no table is taller.
- `sideForms_ok`: each side has six forms. A form has a coefficient for each column of its table; its products name columns of the table, and are at most `2^20`. So no bounds check of the code fails, the lengths that it compares are
  equal, and no growth of the products' buffer overflows.
- `sumUp`, `inputForm`: the sum of a table's three forms at the weights `1`, `ξ`, `ξ²`, in the order in which the code makes it. `busInputs_eq`: the specification's inputs (`busInputs`) are these.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Bus.Balance (BusForm decomposeStep tableSpans FormsProdsLe ScriptReach scriptReach_bind scriptReach_ret)
open ProverAsm.Bus.X64.Balance (scriptReach_of_run)
open ProverAsm.Bus.X64.Balance.Decompose (sideBlks sideLay sideOwners sideW sideBeta forms0)
open ProverAsm.Model.OrchA.BusFollows (Rel Wd widthOf BlockOK)
open ProverAsm.Contract.Bus.TableInputs (scaledForm tableForm tableForm_scaled)

/-! ## The point -/

theorem sumcheckBy_length {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (ms : List (Option E)) (st : σ) {r : List E × σ}, ScriptReach (sumcheckBy round fold ms st) r → r.1.length = ms.length
  | [], _, r, h => by rw [scriptReach_ret h]; rfl
  | _ :: ms, st, r, h => by
    obtain ⟨_, -, h⟩ := scriptReach_bind h
    obtain ⟨c, -, h⟩ := scriptReach_bind h
    obtain ⟨r', h', h⟩ := scriptReach_bind h
    rw [scriptReach_ret h]
    exact congrArg (· + 1) (sumcheckBy_length round fold ms _ h')

theorem sampleN_length : ∀ (n : Nat) {ys : List E}, ScriptReach (Script.sampleN n) ys → ys.length = n
  | 0, ys, h => by rw [scriptReach_ret h]; rfl
  | n + 1, ys, h => by
    obtain ⟨x, -, h⟩ := scriptReach_bind (show ScriptReach (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) ys from h)
    obtain ⟨xs, h', h⟩ := scriptReach_bind h
    rw [scriptReach_ret h]
    exact congrArg (· + 1) (sampleN_length n h')

theorem gkrStepA_length {t₀ t₁ t₂ : Array E} {h : Nat} {s s' : GkrState} (hr : ScriptReach (gkrStepA t₀ t₁ t₂ h s) s') : s'.point.length = h + s.point.length := by
  unfold gkrStepA at hr
  obtain ⟨c, -, hr⟩ := scriptReach_bind hr
  obtain ⟨r, h1, hr⟩ := scriptReach_bind hr
  obtain ⟨_, -, hr⟩ := scriptReach_bind hr
  obtain ⟨_, -, hr⟩ := scriptReach_bind hr
  obtain ⟨_, -, hr⟩ := scriptReach_bind hr
  obtain ⟨y, h2, hr⟩ := scriptReach_bind hr
  rw [scriptReach_ret hr]
  have e1 := sumcheckBy_length _ _ _ _ h1
  have e2 := sampleN_length h h2
  simp only [List.length_append, e1, e2, List.length_map]

theorem gkrLayersA_length (A₀ A₁ A₂ : List (Array E)) : ∀ (n : Nat) (s : GkrState) {s' : GkrState}, ScriptReach (gkrLayersA A₀ A₁ A₂ n s) s' → s'.point.length = n + s.point.length
  | 0, s, s', h => by
    unfold gkrLayersA at h
    rw [scriptReach_ret h, Nat.zero_add]
  | 1, s, s', h => by
    unfold gkrLayersA at h
    obtain ⟨u, h1, h2⟩ := scriptReach_bind h
    have e1 := gkrStepA_length h1
    have e2 := gkrLayersA_length A₀ A₁ A₂ 0 u h2
    omega
  | n + 2, s, s', h => by
    unfold gkrLayersA at h
    split at h
    · obtain ⟨u, h1, h2⟩ := scriptReach_bind h
      have e1 := gkrStepA_length h1
      have e2 := gkrLayersA_length A₀ A₁ A₂ (n + 1) u h2
      omega
    · obtain ⟨u, h1, h2⟩ := scriptReach_bind h
      have e1 := gkrStepA_length h1
      have e2 := gkrLayersA_length A₀ A₁ A₂ n u h2
      omega

/-- **The bus's point has a coordinate for each level of the trees.** -/
theorem point_length {L : Layout} {cols : Array (Array K)} {sp sp' : Sponge} {s : BusState} {bytes : List UInt8} (h : transcriptRun (busAt L cols 3) sp = some (s, sp', bytes)) : s.point.length = busDepth L := by
  have h := scriptReach_of_run h
  obtain ⟨s2, h, h3⟩ := scriptReach_bind (show ScriptReach ((busAt L cols 2).bind (busStep L cols 2)) s from h)
  obtain ⟨s1, h, h2⟩ := scriptReach_bind (show ScriptReach ((busAt L cols 1).bind (busStep L cols 1)) s2 from h)
  obtain ⟨s0, -, h1⟩ := scriptReach_bind (show ScriptReach ((busAt L cols 0).bind (busStep L cols 0)) s1 from h)
  obtain ⟨g, hg, h1⟩ := scriptReach_bind (show ScriptReach ((productsA (busDepth L) (sideLeaves L cols s0.w s0.beta)).bind fun g ↦ .ret { s0 with point := g.1, values := g.2 }) s1 from h1)
  obtain ⟨_, -, h2⟩ := scriptReach_bind (show ScriptReach ((Script.sendList (frameworkValues L cols s1.point)).bind fun _ ↦ .ret s1) s2 from h2)
  obtain ⟨_, -, h3⟩ := scriptReach_bind h3
  rw [scriptReach_ret h3, scriptReach_ret h2, scriptReach_ret h1]
  show g.1.length = _
  unfold productsA at hg
  obtain ⟨g', hg, hr⟩ := scriptReach_bind hg
  rw [scriptReach_ret hr]
  unfold gkrA at hg
  obtain ⟨_, -, hg⟩ := scriptReach_bind hg
  obtain ⟨_, -, hg⟩ := scriptReach_bind hg
  obtain ⟨u, hu, hg⟩ := scriptReach_bind hg
  rw [scriptReach_ret hg]
  exact (gkrLayersA_length _ _ _ _ _ hu).trans (Nat.add_zero _)

/-! ## The forms -/

/-- **Each side has six forms of the tables' widths, with few products.** -/
theorem sideForms_ok {a : BalanceArgs} {s : BusState} (hB : ∃ hs rs, busBlocks hs rs = (a.L.push, a.L.pull, a.L.count)) (hlen : s.point.length = busDepth a.L) {l : Nat} (hl : l < 3) :
    (sideForms a s l).size = 6 ∧ ∀ t (ht : t < (sideForms a s l).size), Wd (widthOf t) (sideForms a s l)[t] ∧ (sideForms a s l)[t].prods.length ≤ 2 ^ 20 := by
  obtain ⟨hs, rs, hB⟩ := hB
  have hok : ∀ b ∈ a.L.push ++ a.L.pull ++ a.L.count, BlockOK b := fun b hb ↦ ProverAsm.Model.OrchA.BusFollows.blockOK_of_mem (by rw [hB]; exact hb)
  have kP := (ProverAsm.Model.OrchA.BusFollows.kappas_side a.L.logMemory a.L.logBytecode a.L.push).1
  have kQ := (ProverAsm.Model.OrchA.BusFollows.kappas_side a.L.logMemory a.L.logBytecode a.L.pull).2.1
  have kC := (ProverAsm.Model.OrchA.BusFollows.kappas_side a.L.logMemory a.L.logBytecode a.L.count).2.2
  have hpush : a.L.push = (busBlocks hs rs).1 := by rw [hB]
  have hpull : a.L.pull = (busBlocks hs rs).2.1 := by rw [hB]
  have init : ∀ l, Rel l forms0 _ := fun l ↦ ProverAsm.Model.OrchA.BusFollows.rel_init l _ ProverAsm.Model.OrchA.BusFollows.shape_forms0 (ProverAsm.Model.OrchA.BusFollows.empty_forms0 l)
  have wide : ∃ V, Rel l (sideForms a s l) V := by
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    · exact ⟨_, ProverAsm.Model.OrchA.BusFollows.rel_side 0 (by omega) 3 (ProverAsm.Model.Bus.Balance.frameworkPush a.L.logMemory a.L.logBytecode) rfl [0, a.L.logMemory, a.L.logBytecode] rfl a.L.push
        (fun b hb ↦ hok b (by simp [hb])) (sideLay a 0) s.point (sideW s.w 0) (sideW s.w 0) (fun _ ↦ rfl) (sideBeta s.beta 0) [] (congrArg (fun k ↦ (stackOffsets k).1) kP)
        (by rw [hlen]; exact ProverAsm.Model.Bus.Balance.layout_mu _ _ _) forms0 _ (init 0) [] 0⟩
    · exact ⟨_, ProverAsm.Model.OrchA.BusFollows.rel_side 1 (by omega) 3 (ProverAsm.Model.Bus.Balance.frameworkPull a.L.logMemory a.L.logBytecode) rfl [0, a.L.logMemory, a.L.logBytecode] rfl a.L.pull
        (fun b hb ↦ hok b (by simp [hb])) (sideLay a 1) s.point (sideW s.w 1) (sideW s.w 1) (fun _ ↦ rfl) (sideBeta s.beta 1) [] (congrArg (fun k ↦ (stackOffsets k).1) kQ)
        (by
          refine (congrArg (fun k ↦ (stackOffsets k).2) kQ).trans ?_
          rw [ProverAsm.Model.OrchA.BusFollows.stackOffsets_snd, hlen, busDepth, ProverAsm.Model.OrchA.BusFollows.busLayout_depth, hpull, ProverAsm.Model.OrchA.BusFollows.total_pull, ← hpush])
        forms0 _ (init 1) [] 0⟩
    · exact ⟨_, ProverAsm.Model.OrchA.BusFollows.rel_side 2 (by omega) 0 [] rfl [] rfl a.L.count
        (fun b hb ↦ hok b (by simp [hb])) (sideLay a 2) s.point (sideW s.w 2) (sideW s.w 2) (fun _ ↦ rfl) (sideBeta s.beta 2) [] (congrArg (fun k ↦ (stackOffsets k).1) kC)
        (by rw [hlen]; exact ProverAsm.Model.Bus.Balance.layout_mu _ _ _) forms0 _ (init 2) [] 0⟩
  obtain ⟨V, h6, -, -, hw⟩ := wide
  refine ⟨h6, fun t ht ↦ ⟨(hw t ht).1, ?_⟩⟩
  have hp := ProverAsm.Model.Bus.Balance.foldl_decomposeStep_prods (lay := sideLay a l) (zeta := s.point) (w := sideW s.w l) (beta := sideBeta s.beta l) (owners := sideOwners a l) (claims := [])
    (sideBlks a l).zipIdx (forms0, []) 0 (ProverAsm.Model.Bus.Balance.forms0_prods tableSpans)
  have e : ((sideBlks a l).zipIdx.map fun bb ↦ ProverAsm.Model.Bus.Balance.blockProds bb.1) = (sideBlks a l).map ProverAsm.Model.Bus.Balance.blockProds := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 (sideBlks a l)]
    rw [List.map_map]
    rfl
  rw [e, Nat.zero_add] at hp
  refine (hp t _ (Array.getElem?_eq_getElem ht)).trans ?_
  obtain ⟨h1, h2, h3⟩ := ProverAsm.Bus.X64.Balance.layout_prods_le hB
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  · exact h1
  · exact h2
  · exact h3

/-! ## The sum -/

/-- One form added to the running one: coefficients pointwise, the products appended, the constants added. -/
def addForm (f g : BusForm) : BusForm := ⟨Array.zipWith (· + ·) f.coeffs g.coeffs, f.prods ++ g.prods, f.constant + g.constant⟩

/-- Side `l`'s form of table `t`. -/
def sideForm (a : BalanceArgs) (s : BusState) (l t : Nat) : BusForm := (sideForms a s l).getD t ⟨#[], [], 0⟩

/-- **The sum of table `t`'s forms after `n` sides**, the first at least, in the order of the code. -/
def sumUp (a : BalanceArgs) (s : BusState) (xi : E) (t : Nat) : Nat → BusForm
  | 0 => scaledForm (sideForm a s 0 t) 1
  | n + 1 => addForm (sumUp a s xi t n) (scaledForm (sideForm a s (n + 1) t) (xi ^ (n + 1)))

/-- Table `t`'s form: its push, pull and count forms at `1`, `ξ`, `ξ²`. -/
def inputForm (a : BalanceArgs) (s : BusState) (xi : E) (t : Nat) : BusForm := sumUp a s xi t 2

theorem tableForm_add (f g : BusForm) : tableForm (addForm f g) = ⟨((tableForm f).coeffs.zip (tableForm g).coeffs).map fun (a, b) ↦ a + b, (tableForm f).prods ++ (tableForm g).prods, (tableForm f).constant + (tableForm g).constant⟩ := by
  simp only [tableForm, addForm, Array.toList_zipWith, List.zip, List.map_zipWith]

theorem sumUp_width {a : BalanceArgs} {s : BusState} (xi : E) (hB : ∃ hs rs, busBlocks hs rs = (a.L.push, a.L.pull, a.L.count)) (hlen : s.point.length = busDepth a.L) {t : Nat} (ht : t < 6) :
    ∀ n ≤ 2, Wd (widthOf t) (sumUp a s xi t n) ∧ (sumUp a s xi t n).prods.length ≤ (n + 1) * 2 ^ 20 := by
  have scaled : ∀ l < 3, ∀ w, Wd (widthOf t) (scaledForm (sideForm a s l t) w) ∧ (scaledForm (sideForm a s l t) w).prods.length ≤ 2 ^ 20 := fun l hl w ↦ by
    obtain ⟨h6, hf⟩ := sideForms_ok hB hlen hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf t (by omega)
    have e : sideForm a s l t = (sideForms a s l)[t]'(by omega) := by simp [sideForm, Array.getD, h6, ht]
    rw [e]
    refine ⟨⟨by simpa [scaledForm] using h1, fun p hp ↦ ?_⟩, by simpa [scaledForm] using h3⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h2 q hq
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨(scaled 0 (by omega) 1).1, by have := (scaled 0 (by omega) 1).2; simpa [sumUp] using this⟩
  | succ n ih =>
    intro hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
    obtain ⟨⟨h4, h5⟩, h6⟩ := scaled (n + 1) (by omega) (xi ^ (n + 1))
    refine ⟨⟨by show (Array.zipWith _ _ _).size = _; rw [Array.size_zipWith, h1, h4, Nat.min_self], fun p hp ↦ (List.mem_append.mp hp).elim (h2 p) (h5 p)⟩, ?_⟩
    show List.length (_ ++ _) ≤ _
    rw [List.length_append]
    omega

/-- **The specification's inputs are the code's**: each table's height, its columns, and `inputForm`. -/
theorem busInputs_eq {a : BalanceArgs} {s : BusState} (xi : E) (hB : ∃ hs rs, busBlocks hs rs = (a.L.push, a.L.pull, a.L.count)) (hlen : s.point.length = busDepth a.L) :
    busInputs a s xi = (List.range 6).map fun t ↦ ⟨a.L.tableLogHeights.getD t 0, (a.colsA.toList.drop (globalColumnBases.getD t 0)).take (widthOf t), tableForm (inputForm a s xi t)⟩ := by
  unfold busInputs ProverAsm.Model.Table.tableInputs
  refine List.map_congr_left fun t ht ↦ ?_
  have ht := List.mem_range.mp ht
  have get : ∀ l < 3, (((busProofOf a s).forms.map fun fs ↦ fs.toList.map fun f ↦ (⟨f.coeffs.toList, f.prods, f.constant⟩ : ProverAsm.Model.Table.BusForm)).getD l []).getD t default = tableForm (sideForm a s l t) := fun l hl ↦ by
    have h6 := (sideForms_ok hB hlen hl).1
    have e : ((busProofOf a s).forms.map fun fs ↦ fs.toList.map fun f ↦ (⟨f.coeffs.toList, f.prods, f.constant⟩ : ProverAsm.Model.Table.BusForm)).getD l [] = (sideForms a s l).toList.map tableForm := by
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      · rfl
      · rfl
      · rfl
    rw [e]
    simp [sideForm, List.getD_eq_getElem?_getD, Array.getD, h6, ht]
  have g0 := get 0 (by omega)
  have g1 := get 1 (by omega)
  have g2 := get 2 (by omega)
  refine congrArg (ProverAsm.Model.Table.TableInput.mk _ _) ?_
  show ProverAsm.Model.Table.BusForm.sum (List.map _ [0, 1, 2]) = _
  have p0 : (powers xi nTrees).getD 0 0 = 1 := rfl
  have p1 : (powers xi nTrees).getD 1 0 = xi ^ (0 + 1) := by
    show 1 * xi = _
    simp
  have p2 : (powers xi nTrees).getD 2 0 = xi ^ (1 + 1) := by
    show 1 * xi * xi = _
    simp [pow_two]
  simp only [List.map_cons, List.map_nil, g0, g1, g2, p0, p1, p2]
  simp only [ProverAsm.Model.Table.BusForm.sum, List.foldl_cons, List.foldl_nil, inputForm, sumUp, tableForm_add, tableForm_scaled]

/-! ## The heights -/

open ProverAsm.Model.OrchA ProverAsm.Model.Orch in
/-- **Each table is no taller than the bus's point is long**, and its height is that of one of the push side's blocks. -/
theorem heights_le {L : Layout} {rows : List Nat} (hH : L.tableLogHeights.length = 6) (hR : rows.length = 6) (hB : busBlocks L.tableLogHeights rows = (L.push, L.pull, L.count)) {t : Nat} (ht : t < 6) :
    L.tableLogHeights.getD t 0 ≤ busDepth L ∧ ∃ b ∈ L.push, b.logRows = L.tableLogHeights.getD t 0 := by
  have hti : t < tables.length := ht
  have htl : t < L.tableLogHeights.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl, Option.getD_some]
  obtain ⟨c, hc⟩ : ∃ c, c ∈ tables[t].flushes.push := by
    have := List.all_eq_true.1 tables_push _ (List.getElem_mem hti)
    cases h : tables[t].flushes.push with
    | nil => rw [h] at this; cases this
    | cons c _ => exact ⟨c, .head _⟩
  have hb : (⟨L.tableLogHeights[t], rows[t]'(by omega), c, tables[t].opcode⟩ : BusBlock) ∈ L.push := by
    rw [show L.push = (busBlocks L.tableLogHeights rows).1 by rw [hB]]
    simp only [busBlocks]
    refine List.mem_flatMap.2 ⟨(tables[t], L.tableLogHeights[t], rows[t]'(by omega)), ?_, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    have hz : t < (List.zip tables (List.zip L.tableLogHeights rows)).length := by simp; omega
    have := List.getElem_mem hz
    simpa [List.getElem_zip] using this
  refine ⟨?_, _, hb, rfl⟩
  have hmem : L.tableLogHeights[t] ∈ ([0, L.logMemory, L.logBytecode] ++ L.push.map (·.logRows)) := List.mem_append_right _ (List.mem_map.2 ⟨_, hb, rfl⟩)
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hmem
  have := le_stackOffsets _ hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjx] at this
  exact this

/-- **The columns of an honest run's witness**: each column of table `t` has `2 ^ τ` entries, `τ` the table's height. -/
theorem honest_cols {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness} (hW : witness? prog input e = some W) :
    ProverAsm.Model.Table.ColsOk W.cols W.layout.tableLogHeights := by
  obtain ⟨κ, img, acc, h⟩ := ProverAsm.Model.OrchA.witness_cols hW
  rw [h]
  exact ProverAsm.Model.Table.ColsOk_colsOf img acc _

/-- **The table sumcheck's run begins with the draw of `ξ`** after the bus. -/
theorem tableStart_run {L : Layout} {cols : Array (Array K)} {sp sp' : Sponge} {s : BusState} {bytes : List UInt8} (h : transcriptRun (busAt L cols 3) sp = some (s, sp', bytes)) :
    transcriptRun (tableStart L cols) sp = some ((s, (ProverAsm.Statement.Transcript.sampled sp').1), (ProverAsm.Statement.Transcript.sampled sp').2, bytes) := by
  unfold tableStart
  rw [ProverAsm.Contract.Bus.transcriptRun_bind, h]
  show Option.map _ (some _) = _
  simp

#guard_axioms honest_cols
#guard_axioms tableStart_run
#guard_axioms point_length
#guard_axioms sideForms_ok
#guard_axioms sumUp_width
#guard_axioms busInputs_eq
#guard_axioms heights_le

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
