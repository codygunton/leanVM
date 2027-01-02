module

public import ProverAsm.Whir.Rec.Weights.SiteGlue
public import ProverAsm.Whir.Open.Calls.DispChunks
public import ProverAsm.Whir.Rec.Commit.SumBase
import ProverAsm.Whir.Open.Free
import ProverAsm.Bus.X64.Fams.Row
import ProverX64V3Clmul.Whir.Glue.Run
import ProverX64V3Clmul.Whir.Glue.Facts
import ProverX64V3Clmul.Whir.FnDisp.Alone
import ProverAsm.Heavy

/-!
# The glue: its job's memory in the recursive prover (x86-64)

- `GlueWords`: the words of the frame by which the job finds its data. `glue_body`: with the tables in place, the job is one of the body's (`ChunkBody`).
- `glue_alone`: the job's trampoline, called by the body itself. `siteRoG`: what the site asks of the read-only data.
- `glue_done`: the elements that the job makes are the glued weight's (`glueTablesA`).
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Open ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob GlueAt glueJob glueLabel glue_ok eAt shuffle TabAt)
open LeanVM.Parameters LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- Two things by their number. -/
def two {α : Type} (x y : α) (i : Fin 2) : α := if i = 0 then x else y

/-- **Where the job finds its data**: the weight's buffer `b`, the scalars at `sp`, the claims' tables `e0` and `e1`. -/
def glueAtR (m0 : MachineData) (b sp e0 e1 : BitVec 64) : GlueAt :=
  ⟨⟨fr m0 608, fr m0 336, fr m0 640, fr m0 960, b⟩, fr m0 288, fr m0 744, fr m0 3136, fr m0 376, sp, two e0 e1⟩

/-- **The job**: the claims' tables `t0` and `t1`, scaled by `lam` and its square, are added to `n` entries, `w` in a chunk. -/
def glueR [Kraken.Labels] (m0 : MachineData) (b sp e0 e1 : BitVec 64) (t0 t1 : List E) (lam : E) (w n : Nat) : ChunkJob :=
  glueJob (glueAtR m0 b sp e0 e1) (two t0 t1) (two lam (lam * lam)) w n

/-- The words that the job reads, in the frame. -/
def gluePtrs (m0 : MachineData) (b sp e0 e1 : BitVec 64) (w n : Nat) : List (Nat × Nat) :=
  [(608, (fr m0 336).toNat), (336, (fr m0 640).toNat), (344, (fr m0 960).toNat), (640, (fr m0 288).toNat), (288, (fr m0 744).toNat), (296, (fr m0 3136).toNat), (304, (fr m0 376).toNat), (744, w),
    (960, b.toNat), (968, w), (976, n), (376, sp.toNat), (384, 2), (3144, e0.toNat), (3152, n), (3192, e1.toNat), (3200, n)]

/-- The regions of the frame that the job reads. -/
def glueFr : List (Nat × Nat) := [(608, 8), (336, 16), (960, 24), (640, 8), (288, 24), (744, 8), (3136, 96), (376, 16)]

/-- The read-only data that the job reads. -/
def glueRo [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf ".LCPI690_0", 32), (addrOf ".LCPI690_1", 16)]

/-- **The job's data** in the memory of `m`: its words, the scalars, the two tables. -/
structure GlueWords [Kraken.Labels] (m0 : MachineData) (b sp e0 e1 : BitVec 64) (t0 t1 : List E) (lam : E) (w n : Nat) (m : MachineData) : Prop where
  words : ∀ x ∈ gluePtrs m0 b sp e0 e1 w n, FrWord m0 x.1 x.2 m
  scalars : EsAt m.dmem sp [lam, lam * lam]
  first : EsAt m.dmem e0 t0 ∧ t0.length = n
  second : EsAt m.dmem e1 t1 ∧ t1.length = n

end

public section

theorem tabs_mem : (".LCPI690_0", shuffle ++ shuffle) ∈ recTables ++ calleeTables ∧ (".LCPI690_1", shuffle) ∈ recTables ++ calleeTables := by heavy_decide

theorem tabs_align : tableAlign ".LCPI690_0" = 32 ∧ tableAlign ".LCPI690_1" = 16 := by decide +kernel

theorem glueRo_sub [Kraken.Labels] : ∀ r ∈ glueRo, r ∈ readOnly := by
  intro r hr
  simp only [glueRo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, tabs_mem.1, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, tabs_mem.2, rfl⟩))

theorem vtG_mem : (glueVtableLabel, glueLabel) ∈ whirVtables := by heavy_decide

/-- The bytes of the elements. -/
theorem es_of {d : DataMem} {a : BitVec 64} {xs : List E} (hw : NoWrap a (24 * xs.length)) (h : ∀ j < xs.length, ∀ i < 24, d.get? (a + BitVec.ofNat 64 (24 * j + i)) = some ((xs.getD j 0).toBytes.getD i 0)) :
    EsAt d a xs := by
  refine ⟨hw, fun i hi ↦ ?_⟩
  have hl := ProverX64V3Clmul.Whir.Chunks.es_length xs
  have hj : i / 24 < xs.length := by omega
  have e := h (i / 24) hj (i % 24) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at e
  rw [e]
  have h1 := ProverAsm.Bus.X64.Fams.esBytes_get? xs (i / 24) (i % 24) (List.getElem?_eq_getElem hj) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, List.getElem?_eq_getElem hi] at h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← h1, Option.getD_some]

theorem es_byte {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {j i : Nat} (hj : j < xs.length) (hi : i < 24) : d.get? (a + BitVec.ofNat 64 (24 * j + i)) = some ((xs.getD j 0).toBytes.getD i 0) := by
  have hl := ProverX64V3Clmul.Whir.Chunks.es_length xs
  have hk : 24 * j + i < (xs.flatMap E.toBytes).length := by omega
  rw [h.2 _ hk]
  have h1 := ProverAsm.Bus.X64.Fams.esBytes_get? xs j i (List.getElem?_eq_getElem hj) hi
  rw [List.getElem?_eq_getElem hk] at h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← h1, Option.getD_some]

/-- **The glued weight, entry by entry.** -/
theorem glued_getD (lam : E) (W t0 t1 : Array E) (h0 : t0.size = W.size) (h1 : t1.size = W.size) :
    (glueTablesA lam W [t0, t1]).size = W.size ∧ ∀ j < W.size, (glueTablesA lam W [t0, t1]).toList.getD j 0 = W.toList.getD j 0 + lam * t0.toList.getD j 0 + lam * lam * t1.toList.getD j 0 := by
  have e : glueTablesA lam W [t0, t1] = Array.zipWith (fun a b ↦ a + lam * lam * b) (Array.zipWith (fun a b ↦ a + lam * b) W t0) t1 := by
    simp only [glueTablesA, List.foldl_cons, List.foldl_nil, one_mul]
  rw [e]
  refine ⟨by simp [h0, h1], fun j hj ↦ ?_⟩
  simp [List.getD_eq_getElem?_getD, hj, h0, h1]

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 s e : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {F' kg w n : Nat} {b pw e0 e1 : BitVec 64} {t0 t1 wl : List E} {lam : E}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The read-only data of the site and `IN_TASK`**, from the entry. -/
theorem siteRoG (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : SiteRo S σ T pool wp tb cell sc taken a.ps m0 siteG.vt (Kraken.label! glueLabel) := by
  have hm := vtG_mem
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf glueVtableLabel) vtableCall (Kraken.label! glueLabel) := hc.2.2.2.2.2.2.1 (glueVtableLabel, glueLabel) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf glueVtableLabel, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(glueVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), rfl⟩, rfl⟩)))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

/-- **The job's trampoline, called by the body itself.** -/
theorem glue_alone (hp : Placed ProverX64V3Clmul.Whir.WhirGlueClosure0.code kg) (hS : 904 ≤ Sd) (hw : 0 < w) (hn : 0 < n) :
    (glueR m0 b pw e0 e1 t0 t1 lam w n).Alone Sd (Kraken.label! glueLabel) := by
  have he : (Kraken.label! glueLabel : Int64) = Host.addrOf kg := hp.label (j := 0) rfl
  rw [he]
  exact ProverX64V3Clmul.Whir.Glue.glue_alone' hp hS hw hn

/-- A table's bytes at a later state. -/
theorem tab_at (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S)
    {t : Label × List UInt8} (ht : t ∈ recTables ++ calleeTables) (hlen : tableAlign t.1 = t.2.length) (hr : ((addrOf t.1, t.2.length) : BitVec 64 × Nat) ∈ glueRo) : TabAt s.dmem t.1 t.2 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ : TableAt m0 S t := hE.pre.2.2.2.2.1.2.2.1 t ht
  refine ⟨fun i hi ↦ ?_, by rw [← hlen]; exact h2⟩
  have R := (ro_of hE hI).sub glueRo_sub
  have hq : InRegions glueRo (addrOf t.1 + BitVec.ofNat 64 i) := ⟨_, hr, inRange_lt' hi⟩
  obtain ⟨a1, -, -, -, -, a6⟩ := R.now H h hq
  refine (L.same _ fun hx ↦ hx.elim (fun hx ↦ a6 (H.stkR.mpr ?_)) fun hx ↦ ?_).trans (a1.trans (h1 i hi))
  · have := H.rsp
    unfold FrLow at hx
    omega
  · exact (R.free _ hq).2.2.2 hx

/-- **What the job reads**: bytes of the frame, of held blocks that are not the weight's, of read-only data. -/
theorem glue_reads (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (hS : recFrame ≤ S) (hpw : (pw, 72) ∈ own) (h0 : Held own e0 (24 * t0.length))
    (h1 : Held own e1 (24 * t1.length)) (hne : b ≠ pw ∧ b ≠ e0 ∧ b ≠ e1) (hw0 : 0 < w) (hwn : w ≤ n) (hn62 : n < 2 ^ 61) :
    ∀ q, (glueR m0 b (off pw 24) e0 e1 t0 t1 lam w n).Reads q → FrLow m0 recFrame q ∨ (InRegions own q ∧ ∀ bb ∈ own, bb.1 = b → ¬ InRange bb.1 bb.2 q) ∨ InRegions glueRo q := by
  have H := home_of hE hI htb
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  have hn0 : 0 < n := by omega
  have fn : ∀ o, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun o ho ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS]
  have nw : ∀ o k, o + k + 48 ≤ recFrame → NoWrap (fr m0 o) k := fun o k ho ↦ by unfold NoWrap; rw [fn o (by omega)]; omega
  have low : ∀ o k, o + k + 48 < recFrame → ∀ q, InRange (fr m0 o) k q → FrLow m0 recFrame q := fun o k ho q hq ↦ by
    rw [inRange_iff (nw o k (by omega)), fn o (by omega)] at hq
    unfold FrLow
    omega
  have hx : ∀ {p : BitVec 64} {k : Nat} {q}, Held own p k → b ≠ p → InRange p k q → InRegions own q ∧ ∀ bb ∈ own, bb.1 = b → ¬ InRange bb.1 bb.2 q := fun {p k q} hh hnp hq ↦ by
    rcases hh with rfl | ⟨c, hc, rfl, hk⟩
    · exact absurd hq (Nat.not_lt_zero _)
    · have hq := Nat.lt_of_lt_of_le hq hk
      exact ⟨⟨c, hc, hq⟩, fun bb hbb he hb ↦ hnp (by rw [← he, own_eq h hbb hc hb hq])⟩
  intro q hq
  rcases hq with (hq | hq | hq) | hq | hq | hq | hq | hq | hq | ⟨i, hq⟩ | hq | hq
  · exact .inl (low 608 8 (by decide) q hq)
  · exact .inl (low 336 16 (by decide) q hq)
  · exact .inl (low 960 24 (by decide) q hq)
  · exact .inl (low 640 8 (by decide) q hq)
  · exact .inl (low 288 24 (by decide) q hq)
  · exact .inl (low 744 8 (by decide) q hq)
  · exact .inl (low 3136 96 (by decide) q hq)
  · exact .inl (low 376 16 (by decide) q hq)
  · refine .inr (.inl (hx (p := pw) (k := 72) (.inr ⟨_, hpw, rfl, Nat.le_refl _⟩) hne.1 ?_))
    have hpl := (own_live h hpw).2.1
    have e : (off pw 24).toNat = pw.toNat + 24 := toNat_add_ofNat _ _ (by unfold NoWrap at hpl; simp only at hpl; omega)
    have hq : InRange (off pw 24) 48 q := hq
    unfold NoWrap at hpl
    simp only at hpl
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact (inRange_iff hpl).mpr (by omega)
  · refine .inr (.inl ?_)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hx h0 hne.2.1 hq
    · exact hx h1 hne.2.2 hq
  · exact .inr (.inr ⟨_, List.mem_cons_self, hq⟩)
  · exact .inr (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩)

/-- **The job's invariant.** -/
theorem glue_inv (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : recFrame ≤ F') (hw : GlueWords m0 b (off pw 24) e0 e1 t0 t1 lam w n s) (hb : Held own b (24 * n)) (hpw : (pw, 72) ∈ own) (h0 : Held own e0 (24 * t0.length))
    (h1 : Held own e1 (24 * t1.length)) (hne : b ≠ pw ∧ b ≠ e0 ∧ b ≠ e1) (hw0 : 0 < w) (hwn : w ≤ n) (hn62 : n < 2 ^ 61) :
    (glueR m0 b (off pw 24) e0 e1 t0 t1 lam w n).ChunkInv s.dmem := by
  have rd := glue_reads (lam := lam) hE hI htb h (by omega) hpw h0 h1 hne hw0 hwn hn62
  have H := home_of hE hI htb
  have hS : recFrame ≤ S := by omega
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  have hn0 : 0 < n := by omega
  obtain ⟨bb, hbb, rfl, hbn⟩ := hb.resolve_left (by omega)
  obtain ⟨-, nbW, -, -, -, nbF⟩ := own_live h hbb
  have fn : ∀ o, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun o ho ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS]
  have e8 : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (fr_off (m0 := m0) o 8).symm
  have eo : ∀ o x, fr m0 o + BitVec.ofNat 64 x = fr m0 (o + x) := fun o x ↦ (fr_off (m0 := m0) o x).symm
  have nw : ∀ o k, o + k + 48 ≤ recFrame → NoWrap (fr m0 o) k := fun o k ho ↦ by unfold NoWrap; rw [fn o (by omega)]; omega
  have outO : ∀ q, InRange bb.1 (24 * n) q → InRange bb.1 bb.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hbn
  have W2 := hw.words
  simp only [gluePtrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at W2
  obtain ⟨w608, w336, w344, w640, w288, w296, w304, w744, w960, w968, w976, w376, w384, w3144, w3152, w3192, w3200⟩ := W2
  refine
    { data := w608, cl := w336, view := by
        show WordAt s.dmem (fr m0 336 + 8#64) 8 _
        rw [e8]; exact w344
      base := w960, widthAt := by
        show WordAt s.dmem (fr m0 960 + 8#64) 8 _
        rw [e8]; exact w968
      len := by
        show WordAt s.dmem (fr m0 960 + BitVec.ofNat 64 16) 8 _
        rw [eo]; exact w976
      width := hw0, noWrap := ⟨nw 608 8 (by decide), nw 336 16 (by decide), nw 960 24 (by decide)⟩
      mapped := fun i hi ↦ L.kept _ ((own_live h hbb).1 i (Nat.lt_of_lt_of_le hi hbn)), fits := by show bb.1.toNat + 24 * n < _; omega
      apart := fun q ho hq ↦ ?_, src := ?_ }
  · have ho := outO q ho
    rcases rd q hq with hq | hq | hq
    · refine h.own_stk H hbb ho (H.stkR.mpr ?_)
      unfold FrLow at hq
      omega
    · exact hq.2 bb hbb rfl ho
    · have hz := (ro_of hE hI).sub glueRo_sub
      obtain ⟨z1, -, z3, z4, -, -⟩ := hz.now H h hq
      obtain ⟨c1, c2, -, -⟩ := hz.free _ hq
      rcases h.own_src hbb ho with (hy | hy | ⟨i, hi, hy⟩) | ⟨r, hr', hy⟩
      · exact c1 hy
      · rw [← z1] at hy
        exact not_none_of_some (hz.now H h hq).2.1 hy
      · obtain ⟨r, hr', hy⟩ := line_region hi hy
        exact c2 ⟨r, List.mem_append_left _ hr', hy⟩
      · exact c2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hy⟩
  · refine ⟨w640, w288, ?_, ?_, w744, w376, ?_, hw.scalars, fun i ↦ ?_,
      nw 640 8 (by decide), nw 288 24 (by decide), nw 744 8 (by decide), nw 3136 96 (by decide), nw 376 16 (by decide), ?_, ?_⟩
    · show WordAt s.dmem (fr m0 288 + BitVec.ofNat 64 8) 8 _
      rw [eo]; exact w296
    · show WordAt s.dmem (fr m0 288 + BitVec.ofNat 64 16) 8 _
      rw [eo]; exact w304
    · show WordAt s.dmem (fr m0 376 + BitVec.ofNat 64 8) 8 _
      rw [eo]; exact w384
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨?_, ?_, hw.first.1, Nat.le_of_eq hw.first.2.symm⟩
        · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 8) 8 _
          rw [eo]; exact w3144
        · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 16) 8 t0.length
          rw [eo, hw.first.2]; exact w3152
      · refine ⟨?_, ?_, hw.second.1, Nat.le_of_eq hw.second.2.symm⟩
        · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 56) 8 _
          rw [eo]; exact w3192
        · show WordAt s.dmem (fr m0 3136 + BitVec.ofNat 64 64) 8 t1.length
          rw [eo, hw.second.2]; exact w3200
    · exact tab_at hE hI h H L hF tabs_mem.1 (tabs_align.1.trans rfl) List.mem_cons_self
    · exact tab_at hE hI h H L hF tabs_mem.2 (tabs_align.2.trans rfl) (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The job is one of the body's**, in a state `s` that the code reaches from the cut with writes to its frame and `IN_TASK` only. -/
theorem glue_body (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : recFrame ≤ F') (hw : GlueWords m0 b (off pw 24) e0 e1 t0 t1 lam w n s) (hb : Held own b (24 * n)) (hpw : (pw, 72) ∈ own) (h0 : Held own e0 (24 * t0.length))
    (h1 : Held own e1 (24 * t1.length)) (hne : b ≠ pw ∧ b ≠ e0 ∧ b ≠ e1) (hw0 : 0 < w) (hwn : w ≤ n) (hn62 : n < 2 ^ 61) :
    ChunkBody siteG m0 recFrame own glueRo (glueR m0 b (off pw 24) e0 e1 t0 t1 lam w n) s := by
  have rd := glue_reads (lam := lam) hE hI htb h (by omega) hpw h0 h1 hne hw0 hwn hn62
  have iv := glue_inv hE hI htb h L hF hFF hw hb hpw h0 h1 hne hw0 hwn hn62
  have hn0 : 0 < n := by omega
  obtain ⟨bb, hbb, rfl, hbn⟩ := hb.resolve_left (by omega)
  have outO : ∀ q, InRange bb.1 (24 * n) q → InRange bb.1 bb.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hbn
  refine ⟨rfl, fun q hq ↦ ?_, fun q hq ↦ ⟨bb, hbb, outO q hq⟩, glue_ok _ _ _ _ _, iv, hn0, ?_⟩
  · rcases hq with hq | hq
    · rcases rd q hq with hq | hq | hq
      · exact .inl ⟨hq, fun ⟨x, hx, _⟩ ↦ (nomatch hx)⟩
      · exact .inr (.inl hq.1)
      · exact .inr (.inr hq)
    · exact .inr (.inl ⟨bb, hbb, outO q hq⟩)
  · show (n + w - 1) / w < 2 ^ 62
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- **The elements that the job makes are the glued weight's.** -/
theorem glue_done {W t0 t1 : Array E} (hW : EsAt s.dmem b W.toList) (h0 : t0.size = W.size) (h1 : t1.size = W.size)
    (hnew : ∀ j < W.size, ∀ i < 24, e.dmem.get? (b + BitVec.ofNat 64 (24 * j + i)) = some ((glueR m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size).new s.dmem j i)) :
    EsAt e.dmem b (glueTablesA lam W [t0, t1]).toList := by
  obtain ⟨g1, g2⟩ := glued_getD lam W t0 t1 h0 h1
  have hl : (glueTablesA lam W [t0, t1]).toList.length = W.size := by rw [Array.length_toList, g1]
  refine es_of (by rw [hl]; exact hW.1) fun j hj i hi ↦ ?_
  rw [hl] at hj
  rw [hnew j hj i hi, g2 j hj]
  have ew : eAt s.dmem (b + BitVec.ofNat 64 (24 * j)) = W.toList.getD j 0 := ProverX64V3Clmul.Whir.Glue.eAt_bytes fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact es_byte hW (by rw [Array.length_toList]; exact hj) hi
  show some ((eAt s.dmem (b + BitVec.ofNat 64 (24 * j)) + lam * t0.toList.getD j 0 + lam * lam * t1.toList.getD j 0).toBytes.getD i 0) = _
  rw [ew]

end

#guard_axioms glue_body
#guard_axioms glue_alone
#guard_axioms glue_done
#guard_axioms siteRoG

end

end ProverAsm.Whir.Rec.Weights
