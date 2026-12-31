module

public import ProverAsm.Model.Segments.Stale.OpExec
public import ProverAsm.Model.Execute.OpKeccak
public import LeanVM.Prover.ExecuteKeccak
import ProverAsm.Model.Execute.EmitMem
import ProverAsm.Heavy

/-!
# The serial memory's `KECCAK` is a step of the ISA on the last memory

`keccak_exec'`: the counterpart of `OpExec.lean`'s lemmas for `KECCAK`: its reads (`keccakReads_exec`), its writes one after another (`puts_exec`), and a placed write, whose words are the statement's `placedWrite` (`placeValue_eq`).
-/

namespace ProverAsm.Model.Segments.Stale

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Mem Plan Run Op Fault GPowTable cellAt runOp keccakReads keccakWrite keccakInputOf placeValue keccakOffsets cellParts)

variable {T : Type} {m m' Y : Mem T} {r r' : Run} {rd : K → Option E}

private theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {i : Nat} (h1 : i < l.length) (h2 : i < l'.length) : R l[i] l'[i] := by
  have := (List.forall₂_iff_get.1 h).2 i h1 h2
  simpa using this

/-- The reads: words whose top limb is zero, each read so on the last memory. -/
private theorem keccakReads_exec [GPowTable T] : ∀ (cs : List Nat) {m m' : Mem T} {reads : List (K × K)}, Good m → keccakReads m cs = .ok (reads, m') →
    ∃ ws : List E, reads = ws.map (fun w ↦ (w.c0, w.c1)) ∧ (∀ w ∈ ws, w.c2 = 0) ∧ Good m' ∧ Grows m m' ∧
      ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y → List.Forall₂ (fun c w ↦ rd (g ^ c) = some w) cs ws
  | [], m, m', reads, hm, h => by
    cases h
    exact ⟨[], rfl, fun _ h ↦ (by cases h), hm, .refl _, fun _ _ _ _ ↦ .nil⟩
  | c :: cs, m, m', reads, hm, h => by
    have h' : (if (m.read c).1.c2 ≠ 0 then throw .keccakInput else keccakReads (m.read c).2.2 cs >>= fun p ↦ pure (((m.read c).1.c0, (m.read c).1.c1) :: p.1, p.2) :
        Except Fault (List (K × K) × Mem T)) = .ok (reads, m') := h
    split at h'
    · cases h'
    · rename_i h0
      obtain ⟨⟨rs, m1⟩, h1, h2⟩ := Exec.bind_ok.1 h'
      cases h2
      obtain ⟨ws, rfl, hz, hg, hl, hr⟩ := keccakReads_exec cs (hm.read c) h1
      refine ⟨(m.read c).1 :: ws, rfl, fun w hw ↦ ?_, hg, (Grows.read m c).trans hl, fun Y rd hF hG ↦ .cons (hF.read_get (hl.trans hG)) (hr Y rd hF hG)⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact not_not.1 h0
      · exact hz w hw

/-- Counted stores one after another. -/
private theorem puts_exec [GPowTable T] {α : Type} {G : Mem T → α → Except Fault (Mem T)} {cell : α → Nat} {val : α → E}
    (hG : ∀ {m m' : Mem T} {x}, G m x = .ok m' → ∃ k, m.putCounted (cell x) (val x) = .ok (k, m')) :
    ∀ (l : List α) {m m' : Mem T}, Good m → l.foldlM G m = .ok m' →
      Good m' ∧ Grows m m' ∧ ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y → ∀ x ∈ l, rd (g ^ cell x) = some (val x)
  | [], m, m', hm, h => by
    cases h
    exact ⟨hm, .refl _, fun _ _ _ _ _ h ↦ (by cases h)⟩
  | x :: l, m, m', hm, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨m1, h1, h2⟩ := Exec.bind_ok.1 h
    obtain ⟨k, h1⟩ := hG h1
    obtain ⟨g1, l1, e1⟩ := putCounted_spec hm h1
    obtain ⟨g2, l2, e2⟩ := puts_exec (G := G) (cell := cell) (val := val) hG l g1 h2
    refine ⟨g2, l1.trans l2, fun Y rd hF hY y hy ↦ ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact e1 Y rd hF (l2.trans hY)
    · exact e2 Y rd hF hY y hy

/-- The words of a placed write are the statement's. -/
private theorem placeValue_eq (ws : List E) (output : KeccakState) (c : Fin 8) :
    (placeValue (ws.map fun w ↦ (w.c0, w.c1)) output c).map (fun p ↦ E.ofLimbs p.1 p.2 0) = Exec.placedWrite c ws (outputValue output) := by
  simp only [placeValue, Exec.placedWrite, List.length_map, List.flatMap_map, List.map_map]
  rfl

private theorem mapM_cells {b : Nat} : ∀ {l cs : List Nat}, l.mapM (fun j ↦ cellAt b j) = .ok cs → cs = l.map (b + ·)
  | [], cs, h => by cases h; rfl
  | j :: l, cs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨c, h1, h⟩ := Exec.bind_ok.1 h
    obtain ⟨cs', h2, h⟩ := Exec.bind_ok.1 h
    cases h
    rw [Execute.cellAt_ok_eq h1, mapM_cells h2]
    rfl

/-- The writes leave the output where the ISA reads it. -/
private theorem keccakWrite_exec [GPowTable T] (hm : Good m) {fp out : Nat} {f : KeccakFlags} {output : KeccakState} (h : keccakWrite m (fp + out) f output = .ok m') :
    Good m' ∧ Grows m m' ∧ ∀ (Y : Mem T) (rd : K → Option E), Final Y rd → Grows m' Y → Exec.KOut rd fp out f output := by
  unfold keccakWrite at h
  split at h
  · rename_i c hc
    have hw : f.written = placedCells c := by simp only [KeccakFlagBits.written, hc]
    obtain ⟨outs, ho, h⟩ := Exec.bind_ok.1 h
    have houts := mapM_cells ho
    dsimp only at h
    obtain ⟨g1, l1, e1⟩ := puts_exec (cell := fun x : Nat × K × K ↦ x.1) (val := fun x ↦ E.ofLimbs x.2.1 x.2.2 0) (fun {m1 m2 x} hx ↦ by
      obtain ⟨p, h1, h2⟩ := Exec.bind_ok.1 (show (m1.putCounted x.1 (E.ofLimbs x.2.1 x.2.2 0) >>= fun p ↦ pure p.2) = Except.ok m2 from hx)
      cases h2
      exact ⟨p.1, h1⟩) _ hm h
    refine ⟨g1, l1, fun Y rd hF hG ↦ ?_⟩
    have e2 := e1 Y rd hF hG
    have hp : (outs.map fun a ↦ ((m.word a).c0, (m.word a).c1)) = (outs.map m.word).map fun w ↦ (w.c0, w.c1) := by
      simp only [List.map_map, Function.comp_def]
    rw [hp] at e2
    have hlo : outs.length = placedCells c := by rw [houts, List.length_map, List.length_range, hw]
    have hlp : (placeValue ((outs.map m.word).map fun w ↦ (w.c0, w.c1)) output c).length = placedCells c := by
      rw [← List.length_map (f := fun p : K × K ↦ E.ofLimbs p.1 p.2 0), placeValue_eq, Exec.placedWrite_length, List.length_map, hlo]
    have hn : 2 * c.val + keccakValueBytes ≤ 16 * placedCells c := by
      have := c.isLt
      simp only [placedCells, placedCellsAt, keccakValueBytes]
      omega
    unfold Exec.KOut
    simp only [hc]
    refine ⟨Exec.placedWrite c (outs.map m.word) (outputValue output), by rw [Exec.placedWrite_length, List.length_map, hlo], fun k hk ↦ ?_, Exec.placedWrite_limb_two c _ _,
      Exec.placedBytes_placedWrite c _ (Exec.outputValue_length output) (by rw [List.length_map, hlo]; exact hn)⟩
    have hk' : k < placedCells c := by rwa [Exec.placedWrite_length, List.length_map, hlo] at hk
    have hz : k < (outs.zip (placeValue ((outs.map m.word).map fun w ↦ (w.c0, w.c1)) output c)).length := by rw [List.length_zip, hlo, hlp]; omega
    have h3 := e2 _ (List.getElem_mem hz)
    simp only [List.getElem_zip] at h3
    have h4 : outs[k]'(by omega) = fp + (out + k) := by
      simp only [houts, List.getElem_map, List.getElem_range]
      omega
    rw [h4] at h3
    rw [h3]
    congr 1
    simp only [← placeValue_eq, List.getElem_map]
  · rename_i hc
    obtain ⟨g1, l1, e1⟩ := puts_exec (cell := fun j ↦ fp + out + j) (val := fun j ↦ cellsOfState output f.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩) (fun {m1 m2 j} hx ↦ by
      obtain ⟨a, h1, h2⟩ := Exec.bind_ok.1 hx
      obtain rfl := Execute.cellAt_ok_eq h1
      obtain ⟨p, h1, h2⟩ := Exec.bind_ok.1 h2
      have h2 : (Except.ok p.2 : Except Fault (Mem T)) = .ok m2 := h2
      cases h2
      exact ⟨p.1, h1⟩) _ hm h
    refine ⟨g1, l1, fun Y rd hF hG ↦ ?_⟩
    unfold Exec.KOut
    simp only [hc]
    intro c hcw
    have h3 := e1 Y rd hF hG c.val (List.mem_range.2 hcw)
    rw [← Nat.add_assoc]
    exact h3.trans (by rw [show (⟨c.val % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = c from Fin.ext (Nat.mod_eq_of_lt c.isLt)])

private theorem mapM_parts {fp : Nat} {parts : Nat → Nat × Nat} : ∀ {l cs : List Nat}, l.mapM (fun c ↦ do cellAt (← cellAt fp (parts c).1) (parts c).2) = .ok cs →
    cs = l.map fun c ↦ fp + ((parts c).1 + (parts c).2)
  | [], cs, h => by cases h; rfl
  | j :: l, cs, h => by
    rw [List.mapM_cons, Execute.cellAt_cellAt] at h
    obtain ⟨c, h1, h⟩ := Exec.bind_ok.1 h
    obtain ⟨cs', h2, h⟩ := Exec.bind_ok.1 h
    cases h
    rw [Execute.cellAt_ok_eq h1, mapM_parts h2]
    rfl

variable {plan : Plan} {ks ks' : Array KeccakState}

/-- `KECCAK` in `runOp`, in its parts. -/
private theorem keccak_parts [GPowTable T] {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {f : KeccakFlags} (h : runOp plan ks m r (.keccak mo tail b8 cap out x f) = .ok (m', r', ks')) :
    ∃ cells reads m1 lanes, (List.range 17).mapM (fun c ↦ do cellAt (← cellAt r.fp (cellParts (keccakOffsets mo tail b8 cap out x) c).1) (cellParts (keccakOffsets mo tail b8 cap out x) c).2) = .ok cells ∧
      keccakReads m cells = .ok (reads, m1) ∧ keccakInputOf f reads = some lanes ∧ keccakWrite m1 (r.fp + out) f (keccakF1600 lanes) = .ok m' ∧ r' = { r with pc := r.pc + 1 } := by
  simp only [runOp] at h
  generalize keccakInputOf f = inp at h ⊢
  generalize keccakF1600 = F at h ⊢
  obtain ⟨cells, h1, h⟩ := Exec.bind_ok.1 h
  obtain ⟨⟨reads, m1⟩, h2, h⟩ := Exec.bind_ok.1 h
  dsimp only at h
  split at h
  · rename_i lanes hl
    obtain ⟨base, h3, h⟩ := Exec.bind_ok.1 h
    obtain ⟨m2, h4, h⟩ := Exec.bind_ok.1 h
    cases h
    rw [Execute.cellAt_ok_eq h3] at h4
    exact ⟨cells, reads, m1, lanes, h1, h2, hl, h4, rfl⟩
  · cases h

public section

theorem keccak_exec' [GPowTable T] (hm : Good m) {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {f : KeccakFlags} {om : Fin 4 → K} {otail ob8 ocap : K} {ox : Fin 2 → K} {l : List Nat}
    (hl : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om otail ob8 ocap ox c) (List.finRange 17) l)
    (hins : l = (List.range 17).map fun c ↦ (cellParts (keccakOffsets mo tail b8 cap out x) c).1 + (cellParts (keccakOffsets mo tail b8 cap out x) c).2)
    (h : runOp plan ks m r (.keccak mo tail b8 cap out x f) = .ok (m', r', ks')) : OpExec (.keccak om otail ob8 ocap (g ^ out) ox f) m m' r r' := by
  obtain ⟨cells, reads, m1, lanes, h1, h2, hlanes, h4, rfl⟩ := keccak_parts h
  clear h
  have hcells : cells = l.map (r.fp + ·) := by
    rw [mapM_parts (parts := cellParts (keccakOffsets mo tail b8 cap out x)) h1, hins]
    simp only [List.map_map, Function.comp_def]
  obtain ⟨ws, rfl, hz, g1, l1, e1⟩ := keccakReads_exec cells hm h2
  rw [Execute.keccakInputOf_eq f ws hz] at hlanes
  obtain ⟨g2, l2, e2⟩ := keccakWrite_exec g1 h4
  refine ⟨g2, l1.trans l2, fun Y rd hF hG ↦ ?_⟩
  have hr := e1 Y rd hF (l2.trans hG)
  have hll : l.length = 17 := by rw [← hl.length_eq, List.length_finRange]
  have hlc : cells.length = 17 := by rw [hcells, List.length_map, hll]
  have hlw : ws.length = 17 := hr.length_eq.symm.trans hlc
  have hout : Exec.kOutput (fun c ↦ ws.getD c.val 0) f = some (keccakF1600 lanes) := by
    unfold Exec.kOutput
    rw [hlanes, Option.map_some]
  have hread : ∀ c : Fin 17, rd (g ^ r.fp * keccakInputCellOffset om otail ob8 ocap ox c) = some (ws.getD c.val 0) := fun c ↦ by
    have hk := forall₂_get hl (i := c.val) (by simp) (by rw [hll]; exact c.isLt)
    simp only [List.getElem_finRange, Fin.cast_mk] at hk
    have hc := forall₂_get hr (i := c.val) (by rw [hlc]; exact c.isLt) (by rw [hlw]; exact c.isLt)
    simp only [hcells, List.getElem_map] at hc
    rw [← hk, ← pow_add, hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlw]; exact c.isLt), Option.getD_some]
  exact Exec.keccak_exec (Exec.readCells_eq hread) hout (e2 Y rd hF hG)

end

end ProverAsm.Model.Segments.Stale

#guard_axioms ProverAsm.Model.Segments.Stale.keccak_exec'
