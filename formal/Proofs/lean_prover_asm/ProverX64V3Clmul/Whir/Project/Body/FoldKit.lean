module

public import ProverX64V3Clmul.Whir.Project.Body.FoldModel
public import ProverX64V3Clmul.Whir.Project.Body.PatBlock

/-!
# The closure of `Terms::project`: the steps of a block's fold

- `HAt.walkB`: a walk with bounds besides the cut's. `HAt.frameB`, `HAt.frameW`: the bytes of the frame that a leaf keeps, and a word that it writes.
- `HAt.setL`: ghosts that the cut does not mention. `HAt.addV`: what a cut says of vector registers, by their lanes.
- `AtFo`: the facts of every cut of the fold: the projection with the block's mass, its fold not pending. `Cols`, `Rows`: the transposed columns and the fold's rows in the frame.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Body

@[expose] public section

/-- The frame's base. -/
def Fx.fb (x : Fx) : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 x.F

/-- The ranges of region `0` in `lims` are off byte `i`, the others are in written regions. -/
def offF (A : Cut2) (lims : List (Nat × Nat × Nat)) (i : Nat) : Prop :=
  ∀ q ∈ lims, if q.1 = 0 then i < q.2.1 ∨ q.2.2 ≤ i else q.1 ∉ A.ro ∧ q.2.2 ≤ sizeAt A.toCut q.1

end

public section

/-- The end of a loop whose counter goes up by `a` to `n`. -/
theorem turn_eq [Host] {E : Env} {i a n : Nat} {v : Bool} (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit a) (.var i)) (.lit n))).eval E = v) (hi : a + (E.vars i).toNat < 2 ^ 64) (hn : n < 2 ^ 64) :
    (a + (E.vars i).toNat = n) = (v = false) := by
  have e : (Sym.eval E (.bin .add .W64 (.lit a) (.var i))).toNat = a + (E.vars i).toNat := by
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 a) (E.vars i)).toNat = _
    rw [ChunkWalk.add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have en : (Sym.eval E (.lit n)).toNat = n := by show (BitVec.ofNat 64 n).toNat = n; rw [BitVec.toNat_ofNat]; omega
  rw [← h, SBool.eval, ChunkWalk.ev_eq, Bool.not_eq_false', decide_eq_true_eq]
  exact propext ⟨fun h ↦ BitVec.eq_of_toNat_eq (by rw [e, en]; exact h), fun h ↦ by rw [← e, ← en]; exact congrArg BitVec.toNat h⟩

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A walk with more bounds.** -/
theorem HAt.walkB (h : HAt x k A new P g st) (hx : Ok x) {code : List Directive} (hp : Placed code k) {j : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} {bs : List (Sym × Nat)}
    (hb : ∀ q ∈ bs, (q.1.eval (A.envAt k g st.data)).toNat < q.2) (hrun : run code j cuts A.i (withB A bs) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (x.c.tr (new ++ x.old)) R st') lv) : Eventually (x.c.tr (new ++ x.old)) R st := by
  have hin := h.regs.within hx h.at2.fixed
  refine walk_thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) hp hrun h.at2.wf hret (hin.rd _ _) (hin.wr _ _) h.at2.pc ?_ cont
  exact { h.at2.m with
    bounds := fun s n hs ↦ by
      rcases List.mem_append.mp (show (s, n) ∈ bs ++ A.S.bounds from hs) with hs | hs
      · exact hb _ hs
      · exact h.at2.m.bounds s n hs }

theorem HAt.fbase (h : HAt x k A new P g st) : g 17 = x.fb := base_eq h.at2.fixed

/-- **A byte of the frame that a leaf keeps.** -/
theorem HAt.frameB (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {lims : List (Nat × Nat × Nat)} (hw : writesWithin S lims = true)
    {i : Nat} (hi : i < x.F + 8) (ho : offF A lims i) : st'.data.dmem.get? (x.fb + BitVec.ofNat 64 i) = st.data.dmem.get? (x.fb + BitVec.ofNat 64 i) := by
  have hfr := hx.frameB h.at2.fixed hi
  rw [h.fbase] at hfr
  have r0 : (A.envAt k g st.data).regions[0]? = some (x.fb, x.F + 8) := by rw [← h.fbase]; show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl
  refine hm.sameOutside_within h.at2.wf hw _ fun ⟨q, hq, bb, sz, hb, e1, e2⟩ ↦ ?_
  have hc := ho q hq
  by_cases h0 : q.1 = 0
  · rw [ite_eq_left h0] at hc
    rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r0.symm.trans hb))
    rw [hfr.2] at e1 e2
    omega
  · rw [ite_eq_right h0] at hc
    have hz : sizeAt A.toCut q.1 = sz := sizeAt_of (show (A.regions g)[q.1]? = some (bb, sz) from hb)
    have := h.at2.wf.disjointOf q.1 0 bb x.fb sz (x.F + 8) hc.1 h0 hb r0
    rw [hfr.2] at e1 e2
    rw [hz] at hc
    omega

/-- **A word of the frame that a leaf writes.** -/
theorem HAt.frameW (h : HAt x k A new P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {i : Nat} (hi : i + 8 ≤ x.F + 8) (h8 : i % 8 = 0) (ha : wal S 0 = true) (ho : wok S 0 i = true) :
    W8 st'.data.dmem (x.fb + BitVec.ofNat 64 i) ((wat S 0 i).eval (A.envAt k g st.data)) := by
  rw [← h.fbase]
  exact wrote8 hm (show (A.regions g)[0]? = some (g 17, x.F + 8) from by rw [Cut.regions_get, h.regs.fr]; rfl) hi h8 ha ho

/-- **Ghosts that the cut does not mention** may have any values. -/
theorem HAt.setL (v : Nat → BitVec 64) : ∀ {l : List Nat} {g : Nat → BitVec 64}, HAt x k A new (fun _ _ ↦ True) g st → (∀ j ∈ l, 18 ≤ j ∧ stFree (some j) A.S = true ∧ A.rs.all (fun p ↦ p.1 != j) = true) →
    ∃ g', HAt x k A new (fun _ _ ↦ True) g' st ∧ ∀ j, g' j = if j ∈ l then v j else g j
  | [], g, h, _ => ⟨g, h, fun j ↦ by simp⟩
  | i :: l, g, h, hl => by
    obtain ⟨g', h1, h2⟩ := HAt.setL v h fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)
    obtain ⟨a1, a2⟩ := hl i (List.mem_cons_self ..)
    refine ⟨_, h1.set (P' := fun _ _ ↦ True) i (v i) a1 a2 trivial, fun j ↦ ?_⟩
    by_cases e : j = i
    · subst e; rw [setG_eq]; simp
    · rw [setG_ne e, h2]; simp [e]

/-- **What a cut says of vector registers**, by their lanes. -/
theorem HAt.addV (h : HAt x k A new P g st) (hB : B = { A with vregs := B.vregs }) (hv : ∀ p ∈ B.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) : HAt x k B new P g st := by
  have hS : B.S = { A.S with vregs := B.vregs } := by rw [hB]; rfl
  have he : B.envAt k g st.data = A.envAt k g st.data := by rw [hB]; rfl
  have hm : Match (B.envAt k g st.data) B.S st.data := by
    rw [he, hS]
    exact { h.at2.m with
      vregs := fun r ls hr ↦ by
        exact hv (r, ls) (vlookup_mem hr) }
  have h2 := h.at2
  have h3 := h.regs
  rw [hB] at hm ⊢
  exact ⟨⟨h2.pc, h2.fixed, h2.wf, hm, h2.kept, h2.frame, h2.outer, h2.born, h2.p⟩, h.hp, ⟨h3.fr, h3.lo, h3.dirty, h3.bound, h3.get, h3.sep⟩, h.p⟩

end

end

end ProverX64V3Clmul.Whir.Project.Walk

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection rowFold)

@[expose] public section

/-- **The transposed columns**: the first `8 n` columns of the block `B`, a byte for each eight of them and each row, from byte `3744` of the frame on. -/
def Cols (x : Fx) (B : Array K) (n : Nat) (d : DataMem) : Prop :=
  ∀ j < n, ∀ r < 64, ∃ u, d.get? (x.fb + BitVec.ofNat 64 (3744 + 64 * j + r)) = some u ∧ ColB B j r u

/-- **The fold's rows**: limb `l` of row `r`, for the limbs below `kk` and the first `n` rows of limb `kk`, from byte `664` of the frame on. -/
def Rows (x : Fx) (eL : Array E) (B : Array K) (kk n : Nat) (d : DataMem) : Prop :=
  ∀ l r, r < 64 → (l < kk ∨ l = kk ∧ r < n) → W8 d (x.fb + BitVec.ofNat 64 (664 + 512 * l + 8 * r)) (limb (fS eL B 128 r) l)

section
variable [Kraken.Labels] (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt)

/-- **At block `h`, whose fold the code computes**: the projection `P` has the block's mass, and no pending fold. -/
structure AtFo (s h : Nat) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rg : AtRg y t o b s P g d
  lo : sLo s ≤ h
  hi : h < sHi y t s
  v110 : (g 110).toNat = h + 1

end

def keepF : List Nat := [110, 113, 114, 115, 117]
def keepsF (σ : List (Nat × Sym)) : Bool := σ.all fun p ↦ Nat.ble 93 p.1 && !keepF.contains p.1

end

public section

/-! ## Facts that stay -/

section
variable [Kraken.Labels] {x : Fx} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {s h n kk : Nat} {P : Projection} {g g' : Nat → BitVec 64} {d d' : MachineData} {σ : List (Nat × Sym)} {V : Env}

theorem keepsF_out (h : keepsF σ = true) {j : Nat} (hj : j < 93 ∨ j ∈ keepF) : gOf σ V j = V.vars j := by
  simp only [keepsF, List.all_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  refine gOf_out fun p hp e ↦ ?_
  obtain ⟨h1, h2⟩ := h p hp
  rw [e] at h1 h2
  exact hj.elim (fun h ↦ by omega) h2

theorem AtFo.to (H : AtFo y t o b s h P g d) (hg : ∀ j, j < 93 ∨ j ∈ keepF → g' j = g j) (hj : Pj y t b P d'.dmem) : AtFo y t o b s h P g' d' :=
  ⟨H.rg.to (fun j h ↦ hg j (h.imp_right fun h ↦ by revert h; simp only [keepF, List.mem_cons, List.not_mem_nil, or_false]; omega)) hj, H.lo, H.hi, by rw [hg _ (.inr (by decide))]; exact H.v110⟩

omit [Kraken.Labels] in
theorem Cols.same {B : Array K} (h : Cols x B n d.dmem) (hn : n ≤ 128) (hs : ∀ i, 3744 ≤ i → i < 3744 + 64 * n → d'.dmem.get? (x.fb + BitVec.ofNat 64 i) = d.dmem.get? (x.fb + BitVec.ofNat 64 i)) :
    Cols x B n d'.dmem := fun j hj r hr ↦ by
  obtain ⟨u, h1, h2⟩ := h j hj r hr
  exact ⟨u, (hs _ (by omega) (by omega)).trans h1, h2⟩

omit [Kraken.Labels] in
theorem Rows.same {eL : Array E} {B : Array K} (h : Rows x eL B kk n d.dmem) (_hk : kk ≤ 2 ∨ n = 0 ∧ kk = 3) (hn : n ≤ 64)
    (hs : ∀ i, 664 ≤ i → i < 664 + 512 * kk + 8 * n → d'.dmem.get? (x.fb + BitVec.ofNat 64 i) = d.dmem.get? (x.fb + BitVec.ofNat 64 i)) :
    Rows x eL B kk n d'.dmem := fun l r hr hl ↦ (h l r hr hl).same fun u hu ↦ by
  rw [shift_add]; exact hs _ (by omega) (by omega)

end

end

end ProverX64V3Clmul.Whir.Project.Body
