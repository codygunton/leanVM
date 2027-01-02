import ProverX64V3Clmul.Shim.ProveJoin.LateTail.Glue
import ProverX64V3Clmul.Shim.ProveJoin.Rows.LateKit
import ProverX64V3Clmul.DropGlue.Fields.Fns
import ProverX64V3Clmul.DropGlue.VecVec.Spec
import ProverX64V3Clmul.DropGlue.Layout.Spec
import ProverAsm.Runtime.X64.HoleOff
import ProverAsm.Heavy

/-!
# The drops before the return of `prove_execution`: the three drop glues

- `Row`: an array's `Vec` with its block; `row_at`: another memory with the same bytes there gives the same addresses.
- `forms_step`, `pair_step`, `layout_step`: the drops of the sides' forms, of the two `Vec`s of columns and of the `Layout`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateTail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverX64V3Clmul.Shim.ProveJoin.LateClaims (Here)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen own_live inRange_lt')
open ProverX64V3Clmul.DropGlue (vecFree optVecFree vecVecFree vecVecReads arrayFree ptrOf GluePre GluePost)
open ProverAsm.Model.End (fieldOf HeapBlock)
open ProverAsm.Contract.Bus.Rows (vecsFree)
open ProverX64V3Clmul.Shim.Drop (Within)

set_option linter.unusedSectionVars false
set_option Elab.async false

/-- **An array's `Vec` at `a`**, with elements of `sz` bytes: no more than the capacity, and in the block of `bl` at its buffer. -/
def Row (d : DataMem) (bl : List (BitVec 64 × Nat)) (a : BitVec 64) (sz : Nat) : Prop := DropGlue.VecOk d a ∧ ∀ c ∈ bl, c.1 = ptrOf d a 1 → sz * fieldOf d a 2 ≤ c.2

/-- `n` bytes at `a` are the same. -/
abbrev SameAt (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

section
variable {d d' : DataMem} {a : BitVec 64} {n sz : Nat}

theorem SameAt.sub (h : SameAt d d' a n) {o m : Nat} (hm : o + m ≤ n) : SameAt d d' (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem field_same (h : SameAt d d' a n) {k : Nat} (hk : 8 * k + 8 ≤ n) : fieldOf d' a k = fieldOf d a k := wordOf_congr (h.sub (o := 8 * k) (m := 8) hk)

theorem vecFree_same (h : SameAt d d' a n) (hn : 16 ≤ n) : vecFree d' a = vecFree d a := by
  unfold vecFree ptrOf
  rw [field_same h (k := 0) (by omega), field_same h (k := 1) (by omega)]

theorem optFree_same (h : SameAt d d' a n) (hn : 16 ≤ n) : optVecFree d' a = optVecFree d a := by
  unfold optVecFree ptrOf
  rw [field_same h (k := 0) (by omega), field_same h (k := 1) (by omega)]

/-- The elements' addresses are the same. -/
theorem array_same {p : BitVec 64} {f f' : BitVec 64 → List (BitVec 64)} (h : ∀ j < n, f' (p + BitVec.ofNat 64 (sz * j)) = f (p + BitVec.ofNat 64 (sz * j))) : arrayFree sz p n f' = arrayFree sz p n f :=
  List.flatMap_congr fun j hj ↦ h j (List.mem_range.mp hj)

theorem elem_same {p : BitVec 64} (h : SameAt d d' p (sz * n)) {j : Nat} (hj : j < n) : SameAt d d' (p + BitVec.ofNat 64 (sz * j)) sz := h.sub (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)

theorem vecVec_eq (d : DataMem) (a : BitVec 64) : vecVecFree d a = vecsFree 24 [0] d a := by
  unfold vecVecFree vecsFree
  congr 1
  exact (array_same fun j _ ↦ by
    show vecFree d (_ + BitVec.ofNat 64 0) ++ [] = _
    rw [List.append_nil, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]).symm

/-- What a `Vec` of `Vec`s frees has its own buffer, if it has elements. -/
theorem Row.mem {bl : List (BitVec 64 × Nat)} (h : Row d bl a sz) (h0 : fieldOf d a 2 ≠ 0) {os : List Nat} : ptrOf d a 1 ∈ vecsFree sz os d a := by
  have h1 : fieldOf d a 2 ≤ fieldOf d a 0 := h.1
  refine List.mem_append_right _ ?_
  unfold vecFree
  rw [ite_eq_right (by omega)]
  exact List.mem_singleton_self _

/-- **The addresses of an array's drop in another memory**, where the header and the block of the array are the same. -/
theorem row_at {b1 bl : List (BitVec 64 × Nat)} {os : List Nat} (hos : ∀ o ∈ os, o + 16 ≤ sz) (h : Row d bl a sz) (hdr : SameAt d d' a 24) (hsub : ∀ c ∈ b1, c ∈ bl) (hmem : ∀ x ∈ vecsFree sz os d a, x ∈ b1.map (·.1))
    (hsame : ∀ b ∈ b1, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) :
    vecsFree sz os d' a = vecsFree sz os d a ∧ DropGlue.VecOk d' a ∧ (fieldOf d' a 2 ≠ 0 → ∃ b ∈ b1, Within (ptrOf d' a 1) (sz * fieldOf d' a 2) b.1 b.2) := by
  have e0 := field_same hdr (k := 0) (by omega)
  have e1 : ptrOf d' a 1 = ptrOf d a 1 := by unfold ptrOf; rw [field_same hdr (k := 1) (by omega)]
  have e2 := field_same hdr (k := 2) (by omega)
  have blk : fieldOf d a 2 ≠ 0 → ∃ b ∈ b1, b.1 = ptrOf d a 1 ∧ sz * fieldOf d a 2 ≤ b.2 := fun h0 ↦ by
    obtain ⟨b, hb, e⟩ := List.mem_map.mp (hmem _ (h.mem h0))
    exact ⟨b, hb, e, h.2 b (hsub b hb) e⟩
  refine ⟨?_, by unfold DropGlue.VecOk; rw [e0, e2]; exact h.1, fun h0 ↦ ?_⟩
  · unfold vecsFree
    rw [e1, e2, vecFree_same hdr (by omega)]
    refine congrArg (· ++ vecFree d a) ?_
    refine array_same fun j hj ↦ List.flatMap_congr fun o ho ↦ ?_
    obtain ⟨b, hb, e, hle⟩ := blk (by omega)
    have hs : SameAt d d' (ptrOf d a 1) (sz * fieldOf d a 2) := fun i hi ↦ hsame b hb _ (e ▸ inRange_lt' (by omega))
    exact vecFree_same ((elem_same hs hj).sub (o := o) (m := 16) (hos o ho)) (Nat.le_refl _)
  · rw [e2] at h0
    obtain ⟨b, hb, e, hle⟩ := blk h0
    rw [e1, e2]
    exact ⟨b, hb, by rw [e], by rw [e]; omega⟩

end

/-! ## The calls -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {k i n : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {d0 : DataMem} {bl rs l b1 : List (BitVec 64 × Nat)} {A : List (BitVec 64)}

local notation "At'" => At rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 bl rs

/-- The bytes of the frame are as at the start of the drops. -/
theorem GlueAt.hdr {o sz p c : Nat} {m : MachineData} (g : GlueAt rt Sr σ' m0 o sz b1 d0 m) (hp : p + c ≤ 2888) : SameAt d0 m.dmem (fr m0 p) c := fun i hi ↦ by
  rw [← fr_add]
  exact g.frame _ (by omega)

/-- **The precondition of a drop glue** of `K` arrays one after the other in the frame. -/
theorem rows_pre {K o sz : Nat} {os : List Nat} {m : MachineData} (hos : ∀ x ∈ os, x + 16 ≤ sz) (ho : o + 24 * K ≤ 2888) (g : GlueAt rt Sr σ' m0 o (24 * K) b1 d0 m) (hrow : ∀ j < K, Row d0 bl (fr m0 (o + 24 * j)) sz)
    (hsub : ∀ c ∈ b1, c ∈ bl) (hmap : b1.map (·.1) = (List.range K).flatMap fun j ↦ vecsFree sz os d0 (fr m0 (o + 24 * j))) :
    (∀ j < K, DropGlue.VecOk m.dmem (fr m0 o + BitVec.ofNat 64 (24 * j))) ∧ GluePre rt Sr σ' [(fr m0 o, 24 * K)] ((List.range K).flatMap fun j ↦ vecsFree sz os m.dmem (fr m0 o + BitVec.ofNat 64 (24 * j)))
      ((List.range K).flatMap fun j ↦ if fieldOf m.dmem (fr m0 o + BitVec.ofNat 64 (24 * j)) 2 = 0 then [] else [(ptrOf m.dmem (fr m0 o + BitVec.ofNat 64 (24 * j)) 1, sz * fieldOf m.dmem (fr m0 o + BitVec.ofNat 64 (24 * j)) 2)]) b1 m := by
  have key := fun j (hj : j < K) ↦ row_at hos (hrow j hj) (g.hdr (p := o + 24 * j) (c := 24) (by omega)) hsub (fun x hx ↦ by rw [hmap]; exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩) g.same
  simp only [fr_add] at key hmap
  refine ⟨fun j hj ↦ (key j hj).2.1, g.rt, g.rule, g.obj, fun o ho ↦ by rw [List.mem_singleton.mp ho]; exact g.got, hmap.trans (List.flatMap_congr fun j hj ↦ ((key j (List.mem_range.mp hj)).1).symm), g.nodup, g.live,
    fun b hb i hi ↦ ⟨fun o ho ↦ by rw [List.mem_singleton.mp ho]; exact (g.off b hb i hi).1, (g.off b hb i hi).2⟩, fun r hr ↦ ?_⟩
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  split at hr
  · exact absurd hr List.not_mem_nil
  · rename_i h0
    rw [List.mem_singleton.mp hr]
    exact (key j (List.mem_range.mp hj)).2.2 h0

theorem forms_free (d : DataMem) (a : BitVec 64) : ProverX64V3Clmul.DropGlue.Fields.busForms3.free d a = (List.range 3).flatMap fun j ↦ vecsFree 72 [0, 24] d (a + BitVec.ofNat 64 (24 * j)) := by
  simp [ProverX64V3Clmul.DropGlue.Fields.Fn.free, ProverX64V3Clmul.DropGlue.Fields.busForms3, ProverX64V3Clmul.DropGlue.Fields.Part.free, ProverX64V3Clmul.DropGlue.Fields.Rows.free, ProverX64V3Clmul.DropGlue.Fields.Rows.freeTo,
    ProverX64V3Clmul.DropGlue.RowSet.upToL, ProverX64V3Clmul.DropGlue.Fields.fsFree, ProverX64V3Clmul.DropGlue.Fields.Fld.free, vecsFree, arrayFree, List.range_succ, off]

/-- What the drop of an array at `o` reads. -/
def arrayReads (d : DataMem) (a : BitVec 64) (sz o : Nat) : List HeapBlock := if fieldOf d (a + BitVec.ofNat 64 o) 2 = 0 then [] else [(ptrOf d (a + BitVec.ofNat 64 o) 1, sz * fieldOf d (a + BitVec.ofNat 64 o) 2)]

theorem reads_rows (d : DataMem) (a : BitVec 64) (R : ProverX64V3Clmul.DropGlue.Fields.Rows) : ProverX64V3Clmul.DropGlue.Fields.Part.reads d a (.rows R) = arrayReads d a R.sz R.o := rfl

theorem reads_buf (d : DataMem) (a : BitVec 64) (o : Nat) : ProverX64V3Clmul.DropGlue.Fields.Part.reads d a (.buf o) = [] := rfl

theorem forms_parts : ProverX64V3Clmul.DropGlue.Fields.busForms3.ps = [.rows ⟨0, 72, [⟨0, false⟩, ⟨24, false⟩], 32, 4, false, 1⟩, .buf 0, .rows ⟨24, 72, [⟨0, false⟩, ⟨24, false⟩], 32, 5, false, 1⟩, .buf 24,
    .rows ⟨48, 72, [⟨0, false⟩, ⟨24, false⟩], 32, 5, false, 1⟩, .buf 48] := rfl

/-- What the drop of six parts reads, the arrays at `x`, `y` and `z`. -/
theorem parts_reads (d : DataMem) (a : BitVec 64) (x y z : ProverX64V3Clmul.DropGlue.Fields.Rows) (u v w : Nat) :
    [.rows x, .buf u, .rows y, .buf v, .rows z, .buf w].flatMap (ProverX64V3Clmul.DropGlue.Fields.Part.reads d a) = arrayReads d a x.sz x.o ++ (arrayReads d a y.sz y.o ++ arrayReads d a z.sz z.o) := by
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, reads_rows, reads_rows, reads_rows, reads_buf, reads_buf, reads_buf, List.nil_append, List.nil_append, List.nil_append, List.append_nil]

theorem range_three {α : Type} (f : Nat → List α) : (List.range 3).flatMap f = f 0 ++ (f 1 ++ f 2) := by simp [List.range_succ]

theorem forms_reads (d : DataMem) (a : BitVec 64) : ProverX64V3Clmul.DropGlue.Fields.busForms3.reads d a = (List.range 3).flatMap fun j ↦ arrayReads d a 72 (24 * j) := by
  unfold ProverX64V3Clmul.DropGlue.Fields.Fn.reads
  rw [forms_parts, parts_reads, range_three]

theorem forms_ok {d : DataMem} {a : BitVec 64} (h : ∀ j < 3, DropGlue.VecOk d (a + BitVec.ofNat 64 (24 * j))) : ProverX64V3Clmul.DropGlue.Fields.busForms3.okAt d a := by
  intro p hp
  simp only [ProverX64V3Clmul.DropGlue.Fields.busForms3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h 0 (by decide), trivial, h 1 (by decide), trivial, h 2 (by decide), trivial]

theorem pair_free (d : DataMem) (a : BitVec 64) : DropGlue.vecVecsFree 2 d a = (List.range 2).flatMap fun j ↦ vecsFree 24 [0] d (a + BitVec.ofNat 64 (24 * j)) :=
  List.flatMap_congr fun _ _ ↦ vecVec_eq _ _

/-- The blocks of the first addresses. -/
theorem At.split {B : List (BitVec 64)} (h : At' i (B ++ A) l σ' st) : ∃ b1 l2, l = b1 ++ l2 ∧ b1.map (·.1) = B ∧ l2.map (·.1) = A ∧ (∀ c ∈ b1, c ∈ bl) ∧ ∀ c ∈ l2, c ∈ bl := by
  obtain ⟨b1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h.addr
  exact ⟨b1, l2, rfl, h1, h2, fun c hc ↦ h.sub c (List.mem_append_left _ hc), fun c hc ↦ h.sub c (List.mem_append_right _ hc)⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0)
include H

/-- **The drop of the three sides' forms.** -/
theorem forms_step (hspec : ProverX64V3Clmul.DropGlue.Fields.busForms3.Spec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : At' i (((List.range 3).flatMap fun j ↦ vecsFree 72 [0, 24] d0 (fr m0 (368 + 24 * j))) ++ A) l σ' st)
    (hrow : ∀ j < 3, Row d0 bl (fr m0 (368 + 24 * j)) 72) {rs' : List (BitVec 64 × Nat)} {E : Env} {regs : List (Reg64 × Sym)} (G : Got S m0 rs' E k (into formsL n [] regs [] []) st.data.dmem s0 st')
    (K : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' (l ++ rs) st'.data) (hdi : reg st'.data .rdi = fr m0 368)
    (cont : ∀ st'' σ'' l2, At' n A l2 σ'' st'' → (∀ r, calleeSaved r = true → reg st''.data r = reg st'.data r) → Eventually (step1 Host.exe) R st'') : Eventually (step1 Host.exe) R st' := by
  obtain ⟨b1, l2, rfl, e1, e2, s1, s2⟩ := h.split
  have h1 := h.here
  rw [List.append_assoc] at h1 K
  refine glue_step H hSr h1 G K (o := 368) (sz := 72) (by decide) (by decide) (hspec σ' b1) (fun g ↦ ?_) (fun _ h ↦ h) fun st'' σ'' h'' hr ↦ cont st'' σ'' l2 ⟨h'', e2, s2⟩ hr
  obtain ⟨g1, g2⟩ := rows_pre (K := 3) (o := 368) (sz := 72) (os := [0, 24]) (by decide) (by decide) g hrow s1 e1
  rw [hdi, forms_free, forms_reads]
  exact ⟨forms_ok g1, g2⟩

/-- **The drop of the two `Vec`s of columns.** -/
theorem pair_step (hhole : HoleOff rt) (hspec : DropGlue.VecVec2DropSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : At' i ((vecVecFree d0 (fr m0 1848) ++ vecVecFree d0 (fr m0 1872)) ++ A) l σ' st)
    (hrow : ∀ j < 2, Row d0 bl (fr m0 (1848 + 24 * j)) 24) {rs' : List (BitVec 64 × Nat)} {E : Env} {regs : List (Reg64 × Sym)} (G : Got S m0 rs' E k (into pairL n [] regs [] []) st.data.dmem s0 st')
    (K : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' (l ++ rs) st'.data) (hdi : reg st'.data .rdi = fr m0 1848)
    (cont : ∀ st'' σ'' l2, At' n A l2 σ'' st'' → Eventually (step1 Host.exe) R st'') : Eventually (step1 Host.exe) R st' := by
  obtain ⟨b1, l2, rfl, e1, e2, s1, s2⟩ := h.split
  have h1 := h.here
  rw [List.append_assoc] at h1 K
  have e1' : b1.map (·.1) = (List.range 2).flatMap fun j ↦ vecsFree 24 [0] d0 (fr m0 (1848 + 24 * j)) := by
    rw [e1, vecVec_eq, vecVec_eq]
    simp [List.range_succ]
  refine glue_step H hSr h1 G K (o := 1848) (sz := 48) (by decide) (by decide) (hspec σ' b1) (fun g ↦ ?_) (fun m' h ↦ ⟨h, ?_⟩) fun st'' σ'' h'' _ ↦ cont st'' σ'' l2 ⟨h'', e2, s2⟩
  · obtain ⟨g1, g2⟩ := rows_pre (K := 2) (o := 1848) (sz := 24) (os := [0]) (by decide) (by decide) g hrow s1 e1'
    rw [hdi, pair_free]
    exact ⟨g1, g2⟩
  · obtain ⟨σ2, hp, -⟩ := h
    exact fun p hp' _ ↦ hhole σ2 _ hp.2.1 p hp'

/-- **The drop of the `Layout`**, whose blocks are `ls`. -/
theorem layout_step {ls : List (BitVec 64 × Nat)} {L : ProverAsm.Model.Layout.LayoutRs} (hspec : DropGlue.Layout.LayoutDropSpec rt Sr 2) (hSr : Sr + 64 + 2888 + 112 ≤ S)
    (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0 i (ls ++ rs) (ls ++ rs) σ' st) (hL : ProverAsm.Contract.Bus.Callees.LayoutIn d0 (fr m0 1896) ls L) (hh : ProverAsm.Contract.Bus.LayoutDrop.layoutHeight L ≤ 2)
    {rs' : List (BitVec 64 × Nat)} {E : Env} {regs : List (Reg64 × Sym)} (G : Got S m0 rs' E k (into layoutL n [] regs [] []) st.data.dmem s0 st')
    (K : KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ' lines' (ls ++ rs) st'.data) (hdi : reg st'.data .rdi = fr m0 1896)
    (cont : ∀ st'' σ'', Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0 n rs rs σ'' st'' → Eventually (step1 Host.exe) R st'') : Eventually (step1 Host.exe) R st' := by
  refine glue_step H (Sr := Sr + 64) hSr h G K (o := 1896) (sz := 208) (by decide) (by decide) (Q := fun m m' ↦ GluePost rt (Sr + 64) σ' ls m m' ∧ HoleKept m m')
    (P := fun m ↦ DropGlue.Layout.LayoutDropSpec rt Sr 2 ∧ GlueAt rt (Sr + 64) σ' m0 1896 208 ls d0 m ∧ reg m .rdi = fr m0 1896) ?_ (fun g ↦ ⟨hspec, g, hdi⟩) (fun _ h ↦ h) fun st'' σ'' h'' _ ↦ cont st'' σ'' h''
  intro m ⟨_, g, hd⟩
  obtain ⟨e1, e2⟩ := hL m.dmem fun p hp ↦ by
    rcases hp with hp | ⟨b, hb, hp⟩
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
      exact g.hdr (p := 1896) (c := 208) (by decide) j hj
    · exact g.same b hb p hp
  have := hspec L σ' hh m
  beta_reduce at this
  rw [hd, ← e2] at this
  exact this ⟨⟨⟨by decide, by decide⟩, g.rt, g.rule, fun o ho ↦ by
    rw [List.mem_singleton.mp ho]
    obtain ⟨h1, h2, h3⟩ := g.obj _ (List.mem_singleton_self _)
    exact ⟨fun i hi ↦ h1 i (by simp only at hi ⊢; omega), by unfold NoWrap at h2 ⊢; simp only at h2 ⊢; omega, fun i hi ↦ h3 i (by simp only at hi ⊢; omega), fun l hl i hi hx ↦ g.got l hl i hi (by unfold InRange at hx ⊢; simp only at hx ⊢; omega)⟩,
    List.pairwise_singleton _ _, fun b hb ↦ (g.live b hb).1, g.nodup, fun b hb i hi ↦ ⟨(g.off b hb i hi).2, fun o ho ↦ by
      rw [List.mem_singleton.mp ho]
      exact fun hx ↦ (g.off b hb i hi).1 (by unfold InRange at hx ⊢; simp only at hx ⊢; omega)⟩⟩, e1⟩

end

#guard_axioms forms_step
#guard_axioms pair_step
#guard_axioms layout_step

end ProverX64V3Clmul.Shim.ProveJoin.LateTail
