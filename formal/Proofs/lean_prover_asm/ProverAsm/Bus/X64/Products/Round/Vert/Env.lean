module

public import ProverAsm.Bus.X64.Products.Round.Vert.EnvRun
public import ProverAsm.Bus.X64.Products.Kit.PathRo
public import ProverAsm.Bus.X64.Products.Round.Frame
public import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Two.MsgEnv
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The vertical fold: what a task reads

`FoldIn`: the objects that the tasks read, as they lie in the frame and in the held blocks. `fold_env`: they are the environment of the task's contract (`VFoldEnvAt`), at 2128 for the pool and at 1344 for the serial loop.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Two (buf_in in_frame ag_frame in_hold vec_of val_blocks)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The blocks of a tree that the tasks read: its scalars, its groups, its runs of ones. -/
def readB (b : TreeBufs) : List (BitVec 64 × Nat) := (Buf.mk b.vp b.vcap).block 24 ++ ((Buf.mk b.gp b.gcap).block 1536 ++ (Buf.mk b.op b.ocap).block 16)

/-- **A tree's arrays** in their blocks. -/
structure Arrays (d : DataMem) (b : TreeBufs) (s : Layer) : Prop where
  values : EsAt d b.vp s.values.toList
  groups : ∀ i (h : i < s.groups.size), GroupAt d (off b.gp (1536 * i)) s.groups[i]
  ones : RangesAt d b.op s.ones
  vcap : s.values.size ≤ b.vcap
  gcap : s.groups.size ≤ b.gcap
  ocap : s.ones.length ≤ b.ocap
  wrap : NoWrap b.gp (1536 * s.groups.size)

/-- The pieces of the frame that a task reads, with its environment at `o`. -/
def foldF (o : Nat) : List (Nat × Nat) := [(o, 56), (648, 24), (1728, 80), (1416, 24), (992, 72), (1216, 120), (1472, 192), (2312, 24)]

/-- **The objects that the tasks read.** -/
structure FoldIn (m0 : MachineData) (L : Fin 3 → TreeBufs) (ls : Fin 3 → Layer) (W : EqBufs) (eq : SplitEq) (c : E) (cs : Nat → Buf) (p : BitVec 64) (cT : Nat) (dst : Nat → BitVec 64) (m : MachineData) : Prop where
  trees : ∀ t : Fin 3, Arrays m.dmem (L t) (ls t) ∧ InWords m0 (L t) (ls t) t.val m
  weights : WeightsAt m.dmem (gf m0 1728) W eq
  runs : ∀ t : Fin 3, (cs t.val).At m.dmem (gf m0 (992 + 24 * t.val)) (coarsen (ls t).ones 1).length ∧ RangesAt m.dmem (cs t.val).ptr (coarsen (ls t).ones 1)
  challenge : X8At m.dmem (gf m0 1472) fun _ ↦ c
  tasks : TaskVec m0 (outN ls) p cT m
  fits : 16 * cT < 2 ^ 61 ∧ NoWrap p (16 * cT) ∧ p ≠ 0
  counts : ∀ u < 3, FW m0 m (1416 + 8 * u) (outN ls u)
  dst : ∀ u < 3, FW m0 m (2312 + 8 * u) (dst u).toNat

/-- The blocks that the tasks read. -/
def foldB (L : Fin 3 → TreeBufs) (W : EqBufs) (cs : Nat → Buf) (p : BitVec 64) (cT : Nat) : List (BitVec 64 × Nat) :=
  (p, 16 * cT) :: (coarseB cs ++ (W.blocks ++ (List.finRange 3).flatMap fun t ↦ readB (L t)))

end

public section

theorem group_keep {d d' : DataMem} {a : BitVec 64} {g : Option Vertical.Group} (h : GroupAt d a g) (hs : Ag d d' a 1536) : GroupAt d' a g := by
  cases g with
  | none => exact fun i hi ↦ by rw [hs i hi]; exact h i hi
  | some g =>
    exact fun j ↦ Round.x8_keep (h j) fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs _ (by omega)

/-- The low four bytes of a word. -/
theorem low4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 32) : WordAt d a 4 v :=
  wordAt_of_digits (Nat.lt_of_lt_of_le hv (by decide)) fun _ hi ↦ h.get? (by omega)

/-- The blocks that the tasks read are some of the tree's. -/
theorem readB_sub {b : TreeBufs} : ∀ x ∈ readB b, x ∈ b.blocks := fun x hx ↦ by
  have one : ∀ {a : BitVec 64} {c z : Nat}, (a, z * c) ∈ [(b.vp, 24 * b.vcap), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)] → 0 < z → x ∈ (Buf.mk a c).block z → x ∈ b.blocks := fun {a c z} hm hz hx ↦ by
    unfold Buf.block at hx
    split at hx
    · cases hx
    · rename_i h0
      rw [List.mem_singleton.mp hx]
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true (Nat.mul_pos hz (Nat.pos_of_ne_zero h0))⟩)
  rcases List.mem_append.mp hx with hx | hx
  · exact one (by simp) (by decide) hx
  rcases List.mem_append.mp hx with hx | hx
  · exact one (by simp) (by decide) hx
  · exact List.mem_append_right _ hx

/-- **The arrays**, from a tree's state. -/
theorem arrays_of [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W own : List (BitVec 64 × Nat)} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {f : Nat}
    (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) {d : DataMem} {p : BitVec 64} {b : TreeBufs} {s : Layer} {tt : Array E} {i : Nat} (h : TreeStateAt d p b s tt i) (hb : ∀ x ∈ b.blocks, x ∈ own) : Arrays d b s := by
  obtain ⟨h1, -, h2, -, h3, -⟩ := tree_sizes hk h hb
  have add : ∀ a b : Nat, off p (a + b) = off (off p a) b := fun a b ↦ by simp only [off, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨⟨-, hv⟩, -, ⟨q, ⟨-, -, hq, -⟩, hg⟩, ⟨q', ⟨-, -, hq', -⟩, ho⟩, -⟩ := h.layer
  obtain ⟨-, -, -, gp, -, -, op⟩ := h.bufs
  have e1 : q = b.gp := BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique (by rw [← add] at hq; exact hq) gp)
  have e2 : q' = b.op := BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique (by rw [← add] at hq'; exact hq') op)
  subst e1 e2
  refine ⟨hv, hg, ho, h1, h2, h3, ?_⟩
  by_cases h0 : b.gcap = 0
  · have : s.groups.size = 0 := by omega
    unfold NoWrap
    omega
  · have := (own_live hk (hb _ (readB_sub (b.gp, 1536 * b.gcap) (List.mem_append_right _ (List.mem_append_left _ (by rw [Buf.block, ite_eq_right h0]; exact List.mem_singleton_self _)))))).2.1
    unfold NoWrap at this ⊢
    simp only at this
    omega

theorem Arrays.keep {hold : List (BitVec 64 × Nat)} {d d' : DataMem} {b : TreeBufs} {s : Layer} (h : Arrays d b s) (ho : OwnSame hold d d') (hb : ∀ x ∈ readB b, x ∈ hold) : Arrays d' b s := by
  have a1 := Buf.ag (b := ⟨b.vp, b.vcap⟩) (z := 24) ho (fun x hx ↦ hb x (List.mem_append_left _ hx)) h.vcap
  have a2 := Buf.ag (b := ⟨b.gp, b.gcap⟩) (z := 1536) ho (fun x hx ↦ hb x (List.mem_append_right _ (List.mem_append_left _ hx))) h.gcap
  have a3 := Buf.ag (b := ⟨b.op, b.ocap⟩) (z := 16) ho (fun x hx ↦ hb x (List.mem_append_right _ (List.mem_append_right _ hx))) h.ocap
  exact { h with
    values := Ag.es h.values (by rw [Array.length_toList]; exact a1)
    groups := fun i hi ↦ group_keep (h.groups i hi) fun j hj ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact a2 _ (by omega)
    ones := Ag.ranges h.ones a3 }

section
variable {m0 : MachineData} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {W : EqBufs} {eq : SplitEq} {c : E} {cs : Nat → Buf} {p : BitVec 64} {cT : Nat} {dst : Nat → BitVec 64}

theorem foldB_runs {t : Nat} (ht : t < 3) : ∀ x ∈ (cs t).block 16, x ∈ foldB L W cs p cT := fun x hx ↦ by
  refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
  match t, ht with
  | 0, _ => exact List.mem_append_right _ (List.mem_append_right _ hx)
  | 1, _ => exact List.mem_append_right _ (List.mem_append_left _ hx)
  | 2, _ => exact List.mem_append_left _ hx

theorem foldB_weights : ∀ x ∈ W.blocks, x ∈ foldB L W cs p cT := fun _ hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hx))

theorem foldB_tree (t : Fin 3) : ∀ x ∈ readB (L t), x ∈ foldB L W cs p cT := fun _ hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hx⟩)))

/-- **The objects stay** where the blocks stay and the frame but for other ranges. -/
theorem FoldIn.keep {m m' : MachineData} (h : FoldIn m0 L ls W eq c cs p cT dst m) {F : List (Nat × Nat)} (hf : FrSame m0 F m.dmem m'.dmem) (hc : ((foldF 2128).tail.all fun r ↦ clear F r.1 r.2) = true)
    (ho : OwnSame (foldB L W cs p cT) m.dmem m'.dmem) : FoldIn m0 L ls W eq c cs p cT dst m' := by
  have cl : ∀ {r : Nat × Nat}, r ∈ (foldF 2128).tail → ∀ {o n : Nat}, r.1 ≤ o → o + n ≤ r.1 + r.2 → Ag m.dmem m'.dmem (gf m0 o) n := fun {r} hr {o n} h1 h2 ↦ by
    have hr2 : r.1 + r.2 ≤ 3072 := (by decide : ∀ r ∈ (foldF 2128).tail, r.1 + r.2 ≤ 3072) r hr
    have a := hf.ag (List.all_eq_true.mp hc r hr) hr2
    intro i hi
    have := a (o - r.1 + i) (by omega)
    rwa [← gf_add, show r.1 + (o - r.1 + i) = o + i by omega, gf_add] at this
  have w : ∀ {r : Nat × Nat}, r ∈ (foldF 2128).tail → ∀ {o v : Nat}, r.1 ≤ o → o + 8 ≤ r.1 + r.2 → FW m0 m o v → FW m0 m' o v := fun {_} hr {o v} h1 h2 h ↦ Ag.word h (cl hr h1 h2)
  have f1 : ((648, 24) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have f2 : ((1728, 80) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have f3 : ((1416, 24) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have f4 : ((992, 72) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have f5 : ((1216, 120) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have f6 : ((1472, 192) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have f7 : ((2312, 24) : Nat × Nat) ∈ (foldF 2128).tail := by decide
  have bp : Ag m.dmem m'.dmem p (16 * cT) := fun i hi ↦ ho (p, 16 * cT) List.mem_cons_self _ (inRange_lt' hi)
  have hle := h.tasks.le
  refine ⟨fun t ↦ ?_, h.weights.keep (cl f2 (Nat.le_refl _) (Nat.le_refl _)) ho foldB_weights, fun t ↦ ?_, Round.x8_keep h.challenge (cl f6 (Nat.le_refl _) (Nat.le_refl _)), ?_, h.fits, fun u hu ↦ w f3 (by simp only; omega) (by simp only; omega) (h.counts u hu),
    fun u hu ↦ w f7 (by simp only; omega) (by simp only; omega) (h.dst u hu)⟩
  · have ht := t.isLt
    obtain ⟨a, i⟩ := h.trees t
    exact ⟨a.keep ho (foldB_tree t), w f5 (by simp only; omega) (by simp only; omega) i.tag, w f5 (by simp only; omega) (by simp only; omega) i.ptr, w f5 (by simp only; omega) (by simp only; omega) i.len, w f5 (by simp only; omega) (by simp only; omega) i.op,
      w f5 (by simp only; omega) (by simp only; omega) i.n⟩
  · have ht := t.isLt
    obtain ⟨a, r⟩ := h.runs t
    exact ⟨a.keep (cl f4 (by simp only; omega) (by simp only; omega)), runs_keep ho (foldB_runs ht) a.le r⟩
  · refine ⟨w f1 (by decide) (by decide) h.tasks.cap, w f1 (by decide) (by decide) h.tasks.ptr, w f1 (by decide) (by decide) h.tasks.len, h.tasks.le, h.tasks.al, fun i hi x hx ↦ ?_⟩
    obtain ⟨z1, z2⟩ := h.tasks.list i hi x hx
    have mv : ∀ {o v : Nat}, o + 8 ≤ 16 * cT → UsizeAt m.dmem (off p o) v → UsizeAt m'.dmem (off p o) v := fun ho hu ↦ Ag.usize hu fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact bp _ (by omega)
    exact ⟨mv (by omega) z1, mv (by omega) z2⟩

/-- **The `SplitEq` at 1728**, as the tasks read it. -/
theorem eq_in [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw' X : List (BitVec 64 × Nat)}
    (H : Home rt S σ T pool wp tb cell sc blocks rw' X m0) {hold : List (BitVec 64 × Nat)} {F : List (Nat × Nat)} {d : DataMem} (h : WeightsAt d (gf m0 1728) W eq) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hF : (1728, 80) ∈ F) :
    SplitEq8At (TaskIn m0 hold F) d (gf m0 1728) eq := by
  have v1 := vec_of h.lo.1
  have v2 := vec_of h.hi.1
  rw [← Array.length_toList] at v1 v2
  have i1 : Within (TaskIn m0 hold F) W.lo.ptr (24 * eq.lo.size) := in_hold (fun x hx ↦ hW x (List.mem_append_left _ (List.mem_append_left _ hx))) h.lo.1.le
  have i2 : Within (TaskIn m0 hold F) W.hi.ptr (24 * eq.hi.size) := in_hold (fun x hx ↦ hW x (List.mem_append_left _ (List.mem_append_right _ hx))) h.hi.1.le
  exact ⟨⟨⟨⟨_, v1, h.lo.2⟩, ⟨_, v2, h.hi.2⟩, h.loBits⟩, in_frame hF (Nat.le_refl _) (Nat.le_refl _), _, _, ⟨v1, h.lo.2⟩, ⟨v2, h.hi.2⟩, i1, i2⟩, gf_wrap H (by decide), W.lo8.ptr, vec_of h.lo8.1, h.lo8.2.2.1,
    by have := h.lo8.2.1; omega, in_hold (fun x hx ↦ hW x (List.mem_append_right _ hx)) h.lo8.1.le, h.lo8.2.2.2⟩

/-- The frame's places are at multiples of 64. -/
theorem gf_align [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw' X : List (BitVec 64 × Nat)}
    (H : Home rt S σ T pool wp tb cell sc blocks rw' X m0) {o : Nat} (ho : o < 3120) : (gf m0 o).toNat % 64 = o % 64 := by
  have h1 := H.gf_nat ho
  have h2 := H.rsp
  have h3 := H.room
  have h4 := H.depth
  have h5 : depth m0 = 3120 + ((rspOf m0).toNat - 48) % 64 := rfl
  omega

set_option maxHeartbeats 1000000 in
/-- **The environment of the fold's tasks**, with its words at `o`. -/
theorem fold_env [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw' X : List (BitVec 64 × Nat)}
    (H : Home rt S σ T pool wp tb cell sc blocks rw' X m0) {m : MachineData} {hold : List (BitVec 64 × Nat)} (hh : ∀ x ∈ foldB L W cs p cT, x ∈ hold) {o : Nat} (ho : o + 56 ≤ 3072) (h : FoldIn m0 L ls W eq c cs p cT dst m)
    (hw : ∀ i < 7, FW m0 m (o + 8 * i) (gf m0 (envO.getD i 0)).toNat) :
    Reads (TaskIn m0 hold (foldF o)) (fun d ↦ VFoldEnvAt (TaskIn m0 hold (foldF o)) d (gf m0 o) (inps ls) c eq fun t ↦ dst t.val) m.dmem := fun d' hd ↦ by
  have m1 : (o, 56) ∈ foldF o := .head _
  have m2 : (648, 24) ∈ foldF o := .tail _ (.head _)
  have m3 : (1728, 80) ∈ foldF o := .tail _ (.tail _ (.head _))
  have m4 : (1416, 24) ∈ foldF o := .tail _ (.tail _ (.tail _ (.head _)))
  have m5 : (992, 72) ∈ foldF o := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have m6 : (1216, 120) ∈ foldF o := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have m7 : (1472, 192) ∈ foldF o := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have m8 : (2312, 24) ∈ foldF o := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have hb : OwnSame hold m.dmem d' := fun b hb q hq ↦ hd q (.inl ⟨b, hb, hq⟩)
  have wd : ∀ {r : Nat × Nat} {o' v : Nat}, r ∈ foldF o → r.1 ≤ o' → o' + 8 ≤ r.1 + r.2 → FW m0 m o' v → WordAt d' (gf m0 o') 8 v := fun {r o' v} hr h1 h2 h ↦ Ag.word h (ag_frame hd hr h1 h2)
  have u : ∀ {r : Nat × Nat} {o' v : Nat}, r ∈ foldF o → r.1 ≤ o' → o' + 8 ≤ r.1 + r.2 → FW m0 m o' v → UsizeAt d' (gf m0 o') v := fun {r o' v} hr h1 h2 h ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt (wd hr h1 h2 h) (h.2 ▸ wordOf_lt_pow _ _ 8)
  have oo : ∀ a i, off (gf m0 a) i = gf m0 (a + i) := fun a i ↦ (gf_add m0 a i).symm
  have e : ∀ i < 7, UsizeAt d' (off (gf m0 o) (8 * i)) (gf m0 (envO.getD i 0)).toNat := fun i hi ↦ by rw [oo]; exact u m1 (by simp only; omega) (by simp only; omega) (hw i hi)
  have e0 := e 0 (by decide)
  rw [show off (gf m0 o) (8 * 0) = gf m0 o from BitVec.add_zero _] at e0
  have V := h.tasks
  obtain ⟨f1, f2, f3⟩ := h.fits
  have hlen := V.le
  have hmp : (p, 16 * cT) ∈ hold := hh _ List.mem_cons_self
  have bp : ∀ {o' v : Nat}, o' + 8 ≤ 16 * cT → UsizeAt m.dmem (off p o') v → UsizeAt d' (off p o') v := fun ho hu ↦ Ag.usize hu fun i hi ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ hmp _ (inRange_lt' (by simp only; omega))
  have hT : ∀ n ≤ cT, Within (TaskIn m0 hold (foldF o)) p (16 * n) := fun n hn i hi ↦ .inl ⟨_, hmp, inRange_lt' (by simp only; omega)⟩
  refine ⟨gf m0 648, gf m0 1728, gf m0 1416, gf m0 992, gf m0 1216, gf m0 1472, gf m0 2312, p, e0, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide),
    ⟨cT, u m2 (Nat.le_refl _) (by decide) V.cap, by rw [oo]; exact u m2 (by decide) (by decide) V.ptr, by rw [oo]; exact u m2 (by decide) (by decide) V.len, hlen, by omega, f3, V.al⟩, gf_wrap H ho, gf_wrap H (by decide),
    by unfold NoWrap at f2 ⊢; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hlen) _) f2, gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), gf_wrap H (by decide), by have := gf_align H (o := 1472) (by decide); omega,
    in_frame m1 (Nat.le_refl _) (Nat.le_refl _), in_frame m2 (Nat.le_refl _) (Nat.le_refl _), hT _ hlen, in_frame m4 (Nat.le_refl _) (Nat.le_refl _), in_frame m5 (Nat.le_refl _) (Nat.le_refl _), in_frame m6 (Nat.le_refl _) (Nat.le_refl _),
    in_frame m7 (Nat.le_refl _) (Nat.le_refl _), in_frame m8 (Nat.le_refl _) (Nat.le_refl _), fun i hi ↦ ?_, eq_in H (h.weights.keep (ag_frame hd m3 (Nat.le_refl _) (Nat.le_refl _)) hb fun x hx ↦ hh x (foldB_weights x hx)) (fun x hx ↦ hh x (foldB_weights x hx)) m3,
    Round.x8_keep h.challenge (ag_frame hd m7 (Nat.le_refl _) (Nat.le_refl _)), fun t ↦ ?_⟩
  · obtain ⟨z1, z2⟩ := V.list i hi _ (List.getElem?_eq_getElem hi)
    have hi' : i < (vfoldTasks (outN ls)).length := hi
    exact ⟨bp (by omega) z1, bp (by omega) z2⟩
  have ht := t.isLt
  obtain ⟨A, I⟩ := h.trees t
  obtain ⟨C, R⟩ := h.runs t
  have A' := A.keep hb fun x hx ↦ hh x (foldB_tree t x hx)
  have inr : ∀ x ∈ readB (L t), x ∈ hold := fun x hx ↦ hh x (foldB_tree t x hx)
  have cr : ∀ x ∈ (cs t.val).block 16, x ∈ hold := fun x hx ↦ hh x (foldB_runs ht x hx)
  have iw : ∀ {j v : Nat}, j + 8 ≤ 40 → FW m0 m (1216 + 40 * t.val + j) v → UsizeAt d' (off (off (gf m0 1216) (40 * t.val)) j) v := fun {j v} hj h ↦ by
    rw [oo, oo]
    exact u m6 (by simp only; omega) (by simp only; omega) h
  refine ⟨?_, ⟨(cs t.val).ptr, ?_, Ag.ranges R (Buf.ag (b := cs t.val) (z := 16) hb cr C.le), ?_, in_hold cr C.le⟩, ⟨fun j hj ↦ ?_, ?_, (L t).op, iw (j := 24) (by decide) (by rw [show 1216 + 40 * t.val + 24 = 1240 + 40 * t.val by omega]; exact I.op),
    iw (j := 32) (by decide) (by rw [show 1216 + 40 * t.val + 32 = 1248 + 40 * t.val by omega]; exact I.n), A'.ones, in_hold (b := ⟨(L t).op, (L t).ocap⟩) (fun x hx ↦ inr x (List.mem_append_right _ (List.mem_append_right _ hx))) A.ocap⟩, ?_⟩
  · rw [oo]
    have := u m4 (o' := 1416 + 8 * t.val) (by simp only; omega) (by simp only; omega) (h.counts t.val ht)
    rwa [show outN ls t.val = Vertical.nOutOf (inps ls) t from by rw [outN, vNOut, dite_eq_left ht]] at this
  · rw [oo]
    exact vec_of (C.keep (ag_frame hd m5 (by simp only; omega) (by simp only; omega)))
  · rw [oo]
    exact in_frame m5 (by simp only; omega) (by simp only; omega)
  · -- The input is mapped.
    have mm : (m.dmem.get? (gf m0 (1216 + 40 * t.val + j))).isSome := by
      have w : ∀ {j' v : Nat}, j' ≤ j → j < j' + 8 → FW m0 m (1216 + 40 * t.val + j') v → (m.dmem.get? (gf m0 (1216 + 40 * t.val + j))).isSome := fun {j' v} h1 h2 h ↦ by
        have := h.1 (j - j') (by omega)
        rwa [← gf_add, show 1216 + 40 * t.val + j' + (j - j') = 1216 + 40 * t.val + j by omega] at this
      rcases Nat.lt_or_ge j 8 with h1 | h1
      · exact w (j' := 0) (by omega) (by omega) I.tag
      rcases Nat.lt_or_ge j 16 with h2 | h2
      · exact w (j' := 8) (by omega) (by omega) (by rw [show 1216 + 40 * t.val + 8 = 1224 + 40 * t.val by omega]; exact I.ptr)
      rcases Nat.lt_or_ge j 24 with h3 | h3
      · exact w (j' := 16) (by omega) (by omega) (by rw [show 1216 + 40 * t.val + 16 = 1232 + 40 * t.val by omega]; exact I.len)
      rcases Nat.lt_or_ge j 32 with h4 | h4
      · exact w (j' := 24) (by omega) (by omega) (by rw [show 1216 + 40 * t.val + 24 = 1240 + 40 * t.val by omega]; exact I.op)
      · exact w (j' := 32) (by omega) (by omega) (by rw [show 1216 + 40 * t.val + 32 = 1248 + 40 * t.val by omega]; exact I.n)
    have ag := ag_frame hd m6 (o := 1216 + 40 * t.val) (n := 40) (by simp only; omega) (by simp only; omega) j hj
    rw [oo, ag, ← gf_add]
    exact mm
  · have tg : WordAt d' (off (gf m0 1216) (40 * t.val)) 8 (if (ls t).groups.size = 0 then 0 else 1) := by rw [oo]; exact wd m6 (by simp only; omega) (by simp only; omega) I.tag
    have ip := iw (j := 8) (by decide) (by rw [show 1216 + 40 * t.val + 8 = 1224 + 40 * t.val by omega]; exact I.ptr)
    have il := iw (j := 16) (by decide) (by rw [show 1216 + 40 * t.val + 16 = 1232 + 40 * t.val by omega]; exact I.len)
    rw [inps_data]
    unfold inLen at il
    by_cases h0 : (ls t).groups.size = 0
    · simp only [h0, ite_true] at tg ip il ⊢
      exact ⟨low4 tg (by decide), _, ip, il, A'.values, in_hold (b := ⟨(L t).vp, (L t).vcap⟩) (fun x hx ↦ inr x (List.mem_append_left _ hx)) A.vcap⟩
    · simp only [h0, ite_false] at tg ip il ⊢
      exact ⟨low4 tg (by decide), _, ip, il, A.wrap, in_hold (b := ⟨(L t).gp, (L t).gcap⟩) (fun x hx ↦ inr x (List.mem_append_right _ (List.mem_append_left _ hx))) A.gcap, A'.groups⟩
  · rw [oo]
    exact u m8 (by simp only; omega) (by simp only; omega) (h.dst t.val ht)

end

end

#guard_axioms fold_env

end ProverAsm.Bus.X64.Products.Vert
