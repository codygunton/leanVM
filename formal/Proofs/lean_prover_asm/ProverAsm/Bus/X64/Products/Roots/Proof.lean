module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Kit.Scalar
import ProverAsm.Bus.X64.Products.Kit.Stage
import ProverAsm.Bus.X64.Products.Roots.Walks
import all ProverAsm.Bus.X64.Products.Roots.Walks
import ProverAsm.Bus.X64.Products.Push.Site
import ProverAsm.Bus.X64.Products.Push.Walks
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Children.Model
import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Contract.Bus.Equiv
import NativeProver.Transcript.Bytes
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The two roots of `prove_products_with` (1207 to 1457)

`root`: from the trees' levels to the head of the first step. The code reads the root of each tree and asserts that those of the first two are equal, which they are (`ProductsCall.root`). It sends the first and the
third. A refused growth of the proof is the one other end.
-/

namespace ProverAsm.Bus.X64.Products.Roots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Push
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.Begin (eq64 ult64 not_eq add64 sub64 shl4 shl4_ofNat mul64 ofNat_word)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The blocks that the frame owns but the proof's. -/
abbrev treesOf (B : Bufs) (g : ProductsArgs) : List (BitVec 64 × Nat) := B.runBlocks g ++ (List.finRange 3).flatMap (B.treeBlocks g)

/-- The buffers with another one for the proof. -/
abbrev setProof (B : Bufs) (pv : TranscriptTier.VecHdr) : Bufs := { B with proof := pv }

theorem tree_mem {B : Bufs} {g : ProductsArgs} (t : Fin 3) : ∀ x ∈ B.treeBlocks g t, x ∈ treesOf B g := fun _ hx ↦ List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hx⟩)

/-- **A tree's levels with their `Vec` at another place.** -/
theorem _root_.ProverAsm.Bus.X64.Products.Frame.TreeAt.move {g : ProductsArgs} {m0 m m' : MachineData} {B : Bufs} {o o' n : Nat} {t : Fin 3} {own : List (BitVec 64 × Nat)} (h : TreeAt g m0 B o n t m)
    (hf : (B.outer t).At m'.dmem (gf m0 o') (g.D + 1)) (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ B.treeBlocks g t, x ∈ own) : TreeAt g m0 B o' n t m' := by
  refine ⟨hf, fun i hi ↦ ?_⟩
  obtain ⟨xs, h1, h2, h3⟩ := h.levels i hi
  have hout := Buf.ag (z := 24) ho (fun x hx ↦ hb x (List.mem_append_left _ hx)) h.outer.le
  exact ⟨xs, h1.keep (hout.part (by omega)), Ag.es h2 (Buf.ag ho (fun x hx ↦ hb x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), hx⟩))) h1.le), h3⟩

/-- A `Vec`'s words, as the frame's. -/
theorem at_words {b : Buf} {m0 : MachineData} {d : DataMem} {o n : Nat} (h : b.At d (gf m0 o) n) : WordAt d (gf m0 o) 8 b.cap ∧ WordAt d (gf m0 (o + 8)) 8 b.ptr.toNat ∧ WordAt d (gf m0 (o + 16)) 8 n := by
  rw [gf_add, gf_add]
  exact ⟨ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.cap, ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.ptr, ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h.len⟩

/-- A `Vec` from its words. -/
theorem at_of_words {b : Buf} {m0 : MachineData} {d d' : DataMem} {a : BitVec 64} {o n : Nat} (h : b.At d a n) (h1 : WordAt d' (gf m0 o) 8 b.cap) (h2 : WordAt d' (gf m0 (o + 8)) 8 b.ptr.toNat)
    (h3 : WordAt d' (gf m0 (o + 16)) 8 n) : b.At d' (gf m0 o) n := by
  rw [gf_add] at h2 h3
  exact ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt h1 h.cap.1, ProverAsm.Bus.X64.usizeAt_of_wordAt h2 h.ptr.1, ProverAsm.Bus.X64.usizeAt_of_wordAt h3 h.len.1, h.le, h.small, h.ne, h.aligned⟩

/-- The value of a place's limb is the scalar's. -/
theorem limbsOf {p : Place} {v : Nat → BitVec 64} {x : E} (h : ∀ i < 3, val v (p.limb.getD i (.lit 0)) = lwk i x) : LimbsOf p v x := fun i hi t ht ↦ by
  rw [h i hi]
  have := ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? [x] (e := 0) Nat.one_pos hi ht
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.lwk_eq hi, List.getD_eq_getElem?_getD]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_zero, Nat.zero_add] at this
  rw [this]
  rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {B : Bufs} {R : MachineState → Prop}

/-- **Between the levels and the first step**: `n` is the word at 2608; the trees are at 2624 and the three roots at 2720. -/
structure Read (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (B : Bufs)
    (pv : TranscriptTier.VecHdr) (sp : Sponge) (bytes : List UInt8) (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines (treesOf B g ++ pv.block 1 ++ []) m
  rbp : reg m .rbp = rspOf m0 - 8#64
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ 59)
  fixed : Fixed tb g m0 B m
  stored : FW m0 m 328 (g.leaves 0).values.length
  rounds : FW m0 m 2608 384307168202282326
  built : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) (g.D + 1) u m
  roots : EsAt m.dmem (gf m0 2720) [rootOf g.D (g.P 0), rootOf g.D (g.P 0), rootOf g.D (g.P 2)]
  transcript : TranscriptIn σ' m.dmem (reg m0 .rdx) g.ps sp bytes pv

local notation "Read'" => Read rt S σ T pool wp tb cell sc g m0
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- **The state goes on**, with other blocks for the proof. -/
theorem Read.keep {σ'' : RtState} {pv pv' : TranscriptTier.VecHdr} {sp sp' : Sponge} {bytes bytes' : List UInt8} {m m' : MachineData} {L : List (Nat × Nat)} (h : Read' σ' lines B pv sp bytes m)
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ'' lines (treesOf B g ++ pv'.block 1 ++ []) m') (hb : reg m' .rbp = reg m .rbp) (h13 : reg m' .r13 = reg m .r13)
    (hf : FrSame m0 L m.dmem m'.dmem) (hc : ((fixedOffs.all fun o ↦ clear L o && Nat.ble (o + 8) 3072) && (clear L 328 && clear L 2608 && clear L 2624 72 && clear L 2720 72)) = true) (ho : OwnSame (treesOf B g) m.dmem m'.dmem)
    (hT : TranscriptIn σ'' m'.dmem (reg m0 .rdx) g.ps sp' bytes' pv') : Read' σ'' lines B pv' sp' bytes' m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hc1, ⟨⟨hc2, hc3⟩, hc4⟩, hc5⟩ := hc
  refine ⟨hk, hb.trans h.rbp, h13.trans h.r13, h.fixed.keep hf hc1 ho fun x hx ↦ List.mem_append_left _ hx, hf.word hc2 (by decide) h.stored, hf.word hc3 (by decide) h.rounds,
    fun u ↦ (h.built u).keep ?_ ho (tree_mem u), Ag.es h.roots (hf.ag hc5 (Nat.le_of_ble_eq_true rfl)), hT⟩
  have := (hf.ag hc4 (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
  rwa [off, ← gf_add] at this

omit [Host] in
/-- The root of a tree is the first element of its last level. -/
theorem root_eq {u : Fin 3} {xs : List E} (h : StoresLevel xs ((layersOf g u).getD g.D #[])) : rootOf g.D (g.P u) = xs.getD 0 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := h3 0 (by omega)
  show ((layersOf g u).getD g.D #[]).getD 0 0 = _
  rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rfl

/-- **A tree's last level**, for the code that reads its root: the level's words and the root's. -/
theorem last_level (H : Home') {own : List (BitVec 64 × Nat)} {f n o : Nat} {m : MachineData} (hk : KeptAt rt S σ T pool wp tb cell sc f (taken g) (g.regions m0) m0 σ' lines own m) {u : Fin 3}
    (h : TreeAt g m0 B o n u m) (hn : g.D < n) (hb : ∀ x ∈ B.treeBlocks g u, x ∈ own) (hnd : (B.treeBlocks g u).Nodup) : ∃ l, 0 < l ∧ l < 2 ^ 64 ∧
      (Seen S m0 m.dmem ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D), 24) ∧ ∃ b ∈ own, b ∈ B.treeBlocks g u ∧ ∀ q, InRange ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D)) 24 q → InRange b.1 b.2 q) ∧
      (Seen S m0 m.dmem ((B.level u g.D).ptr, 24) ∧ ∃ b ∈ own, b ∈ B.treeBlocks g u ∧ ∀ q, InRange (B.level u g.D).ptr 24 q → InRange b.1 b.2 q) ∧
      Apart ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D)) 24 (B.level u g.D).ptr 24 ∧
      ByteWord m.dmem ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D) + BitVec.ofNat 64 8) 8 (B.level u g.D).ptr ∧ ByteWord m.dmem ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D) + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 l) ∧
      ∀ j < 3, ByteWord m.dmem ((B.level u g.D).ptr + BitVec.ofNat 64 (8 * j)) 8 (lwk j (rootOf g.D (g.P u))) := by
  obtain ⟨xs, h1, h2, h3⟩ := h.levels g.D le_rfl
  have h3 := h3 hn (.inr rfl)
  have h0 := h3.1
  have c1 := h.outer.le
  have c2 := h1.le
  have b1 : ((B.outer u).ptr, 24 * (B.outer u).cap) ∈ B.treeBlocks g u := List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self)
  have b2 : ((B.level u g.D).ptr, 24 * (B.level u g.D).cap) ∈ B.treeBlocks g u := List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.D, List.mem_range.mpr (by omega), by
    rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self⟩)
  have s1 := (own_seen H hk (hb _ b1)).part (o := 24 * g.D) (k := 24) (by simp only; omega) (by decide)
  have s2 : Seen S m0 m.dmem ((B.level u g.D).ptr, 24) := by
    have := (own_seen H hk (hb _ b2)).part (o := 0) (k := 24) (by simp only; omega) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have l1 := own_live hk (hb _ b1)
  have l2 := own_live hk (hb _ b2)
  have i1 : ∀ q, InRange ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D)) 24 q → InRange (B.outer u).ptr (24 * (B.outer u).cap) q := fun q hq ↦ by
    have e : ((B.outer u).ptr + BitVec.ofNat 64 (24 * g.D)).toNat = (B.outer u).ptr.toNat + 24 * g.D := toNat_add_ofNat _ _ (by have := l1.2.2.2.2.2; simp only at this; omega)
    have := (inRange_iff s1.noWrap).mp hq
    exact (inRange_iff l1.2.1).mpr (by simp only at this ⊢; omega)
  have i2 : ∀ q, InRange (B.level u g.D).ptr 24 q → InRange (B.level u g.D).ptr (24 * (B.level u g.D).cap) q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by omega)
  refine ⟨xs.length, h0, h1.len.1, ⟨s1, _, hb _ b1, b1, i1⟩, ⟨s2, _, hb _ b2, b2, i2⟩, ?_, .of (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h1.ptr) rfl,
    .ofNat (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h1.len), fun j hj ↦ ?_⟩
  · refine Fragment.apart_of_disjoint (by decide) (by decide) s1.noWrap s2.noWrap fun q h4 h5 ↦ ?_
    have e := own_eq hk (hb _ b1) (hb _ b2) (i1 q h4) (i2 q h5)
    have h6 := List.nodup_append.mp hnd
    exact h6.2.2 _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self) _ (List.mem_flatMap.mpr ⟨g.D, List.mem_range.mpr (by omega), by
      rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self⟩) e
  · rw [root_eq h3]
    have := esAt_words h2 (e := 0) (m := j) h0 hj
    rw [Nat.mul_zero, Nat.zero_add] at this
    exact .of this rfl

omit [Host] in
/-- The blocks of the trees: each is one tree's. -/
theorem trees_nodup {B : Bufs} {l : List (BitVec 64 × Nat)} (h : (treesOf B g ++ l).Nodup) : (∀ u, (B.treeBlocks g u).Nodup) ∧ ∀ u u', u ≠ u' → ∀ b ∈ B.treeBlocks g u, b ∉ B.treeBlocks g u' := by
  have h1 := List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_append.mp h).1).2.1
  refine ⟨fun u ↦ h1.1 u (List.mem_finRange u), fun u u' hne b hb hb' ↦ ?_⟩
  have h2 : (List.finRange 3).Pairwise fun u u' ↦ ∀ b ∈ B.treeBlocks g u, b ∉ B.treeBlocks g u' := h1.2.imp fun h b hb hb' ↦ h hb hb'
  have h3 : ∀ u u' : Fin 3, u < u' → ∀ b ∈ B.treeBlocks g u, b ∉ B.treeBlocks g u' := by
    have h2 := List.pairwise_iff_getElem.mp h2
    intro u u' hlt
    have := h2 u.val u'.val (by simp) (by simp) hlt
    simpa using this
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h3 u u' hlt b hb hb'
  · exact h3 u' u hlt b hb' hb

/-- **The roots are read** (1207 to 1272). -/
theorem read_roots (H : Home') (hroot : rootOf g.D (g.P 1) = rootOf g.D (g.P 0)) (hp : Placed productsCode k) (hD : g.D < 60) (h : RootHead rt S σ T pool wp tb cell sc g m0 σ' lines B st.data)
    (hpc : st.pc = Host.addrOf (k + 1207)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 1272) → Read' σ' lines B B.proof g.ps.sponge [] st'.data → reg st'.data .rax = reg m0 .rdx → reg st'.data .rbx = lwk 0 (rootOf g.D (g.P 0)) →
      reg st'.data .r14 = lwk 1 (rootOf g.D (g.P 0)) → reg st'.data .r15 = lwk 2 (rootOf g.D (g.P 0)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have eo : B.blocks g = treesOf B g ++ B.proof.block 1 ++ [] := by rw [List.append_nil]; rfl
  have hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines (treesOf B g ++ B.proof.block 1 ++ []) st.data := eo ▸ (kept_body H).mp h.kept
  have hnd := trees_nodup (g := g) (by rw [← List.append_assoc]; exact own_nodup hk)
  have hin : ∀ u, ∀ x ∈ B.treeBlocks g u, x ∈ treesOf B g ++ B.proof.block 1 ++ [] := fun u x hx ↦ List.mem_append_left _ (List.mem_append_left _ (tree_mem u x hx))
  have lv := fun u ↦ last_level H hk (h.built u) (Nat.lt_succ_self _) (hin u) (hnd.1 u)
  obtain ⟨l0, a0, b0, ⟨c0, x0, hx0, tx0, ix0⟩, ⟨d0, y0, hy0, ty0, iy0⟩, e0, f0, g0, h0⟩ := lv 0
  obtain ⟨l1, a1, b1, ⟨c1, x1, hx1, tx1, ix1⟩, ⟨d1, y1, hy1, ty1, iy1⟩, e1, f1, g1, h1⟩ := lv 1
  obtain ⟨l2, a2, b2, ⟨c2, x2, hx2, tx2, ix2⟩, ⟨d2, y2, hy2, ty2, iy2⟩, e2, f2, g2, h2⟩ := lv 2
  have hps : (reg m0 .rdx, TranscriptTier.psSize) ∈ Kit.written g m0 := (psIn g m0).state
  have sps : Seen S m0 st.data.dmem (reg m0 .rdx, 288) := rw_seen H hk hps (Nat.succ_pos _)
  -- Parts of blocks of two trees are apart, and so are parts of a block and the `ProverState`.
  have ab : ∀ {u u' : Fin 3} {r r' x y : BitVec 64 × Nat}, u ≠ u' → Seen S m0 st.data.dmem r → Seen S m0 st.data.dmem r' → x ∈ B.treeBlocks g u → y ∈ B.treeBlocks g u' → (∀ q, InRange r.1 r.2 q → InRange x.1 x.2 q) →
      (∀ q, InRange r'.1 r'.2 q → InRange y.1 y.2 q) → Apart r.1 r.2 r'.1 r'.2 := fun hne s1 s2 hx hy i1 i2 ↦ Fragment.apart_of_disjoint s1.pos s2.pos s1.noWrap s2.noWrap fun q h1 h2 ↦
    hnd.2 _ _ hne _ hx (own_eq hk (hin _ _ hx) (hin _ _ hy) (i1 q h1) (i2 q h2) ▸ hy)
  have ap : ∀ {r x : BitVec 64 × Nat}, Seen S m0 st.data.dmem r → x ∈ treesOf B g ++ B.proof.block 1 ++ [] → (∀ q, InRange r.1 r.2 q → InRange x.1 x.2 q) → Apart r.1 r.2 (reg m0 .rdx) 288 := fun s1 hx i1 ↦
    Fragment.apart_of_disjoint s1.pos (by decide) s1.noWrap sps.noWrap fun q h1 h2 ↦ hk.own_rw H hx (i1 q h1) ⟨_, hps, h2⟩
  let vs : List (BitVec 64) := [(B.outer 0).ptr + BitVec.ofNat 64 (24 * g.D), (B.outer 1).ptr + BitVec.ofNat 64 (24 * g.D), (B.outer 2).ptr + BitVec.ofNat 64 (24 * g.D), (B.level 0 g.D).ptr, (B.level 1 g.D).ptr,
    (B.level 2 g.D).ptr, reg m0 .rdx, rspOf m0 - 8#64, BitVec.ofNat 64 g.D, BitVec.ofNat 64 (3 * g.D), BitVec.ofNat 64 (B.outer 0).cap, (B.outer 0).ptr, BitVec.ofNat 64 (g.D + 1), BitVec.ofNat 64 (B.outer 1).cap,
    (B.outer 1).ptr, BitVec.ofNat 64 (g.D + 1), BitVec.ofNat 64 (B.outer 2).cap, (B.outer 2).ptr, BitVec.ofNat 64 (g.D + 1), lwk 0 (rootOf g.D (g.P 0)), lwk 1 (rootOf g.D (g.P 0)), lwk 2 (rootOf g.D (g.P 0)),
    lwk 0 (rootOf g.D (g.P 1)), lwk 1 (rootOf g.D (g.P 1)), lwk 2 (rootOf g.D (g.P 1)), lwk 0 (rootOf g.D (g.P 2)), lwk 1 (rootOf g.D (g.P 2)), lwk 2 (rootOf g.D (g.P 2)), BitVec.ofNat 64 l0, BitVec.ofNat 64 l1,
    BitVec.ofNat 64 l2]
  let rs : List (BitVec 64 × Nat) := [((B.outer 0).ptr + BitVec.ofNat 64 (24 * g.D), 24), ((B.outer 1).ptr + BitVec.ofNat 64 (24 * g.D), 24), ((B.outer 2).ptr + BitVec.ofNat 64 (24 * g.D), 24), ((B.level 0 g.D).ptr, 24),
    ((B.level 1 g.D).ptr, 24), ((B.level 2 g.D).ptr, 24), (reg m0 .rdx, 288)]
  have hrs : atRoots.regions (ghosts m0 vs) = frameReg m0 :: rs := rfl
  have hseen : ∀ r ∈ rs, Seen S m0 st.data.dmem r := fun r hr ↦ by
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [c0, c1, c2, d0, d1, d2, sps]
  have hpw : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine .cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)))))) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [ab (by decide : (0 : Fin 3) ≠ 1) c0 c1 tx0 tx1 ix0 ix1, ab (by decide : (0 : Fin 3) ≠ 2) c0 c2 tx0 tx2 ix0 ix2, e0, ab (by decide : (0 : Fin 3) ≠ 1) c0 d1 tx0 ty1 ix0 iy1,
        ab (by decide : (0 : Fin 3) ≠ 2) c0 d2 tx0 ty2 ix0 iy2, ap c0 hx0 ix0]
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [ab (by decide : (1 : Fin 3) ≠ 2) c1 c2 tx1 tx2 ix1 ix2, ab (by decide : (1 : Fin 3) ≠ 0) c1 d0 tx1 ty0 ix1 iy0, e1, ab (by decide : (1 : Fin 3) ≠ 2) c1 d2 tx1 ty2 ix1 iy2, ap c1 hx1 ix1]
    · rcases hr with rfl | rfl | rfl | rfl
      exacts [ab (by decide : (2 : Fin 3) ≠ 0) c2 d0 tx2 ty0 ix2 iy0, ab (by decide : (2 : Fin 3) ≠ 1) c2 d1 tx2 ty1 ix2 iy1, e2, ap c2 hx2 ix2]
    · rcases hr with rfl | rfl | rfl
      exacts [ab (by decide : (0 : Fin 3) ≠ 1) d0 d1 ty0 ty1 iy0 iy1, ab (by decide : (0 : Fin 3) ≠ 2) d0 d2 ty0 ty2 iy0 iy2, ap d0 hy0 iy0]
    · rcases hr with rfl | rfl
      exacts [ab (by decide : (1 : Fin 3) ≠ 2) d1 d2 ty1 ty2 iy1 iy2, ap d1 hy1 iy1]
    · rw [hr]
      exact ap d2 hy2 iy2
  have base := fun {i : Nat} {r : BitVec 64 × Nat} (hi : rs[i]? = some r) ↦ base_at (d := st.data) (k := k) hrs hi
  have o0 := at_words (o := 672) (h.built 0).outer
  have o1 := at_words (o := 696) (h.built 1).outer
  have o2 := at_words (o := 720) (h.built 2).outer
  have al : ∀ p : BitVec 64, BinOp.add.apply .W64 p (BinOp.mul.apply .W64 (BitVec.ofNat 64 (3 * g.D)) (BitVec.ofNat 64 8)) = p + BitVec.ofNat 64 (24 * g.D) + BitVec.ofInt 64 0 := fun p ↦ by
    rw [add64, mul64, ← BitVec.ofNat_mul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 2
    omega
  have lt1 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 (g.D + 1))) = true → False := fun hx ↦ by
    have := not_eq hx
    rw [ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    have := of_decide_eq_false this
    omega
  have ne0 : ∀ {l : Nat}, 0 < l → l < 2 ^ 64 → CmpOp.eq.apply .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 0) = true → False := fun {l} h0 h1 hx ↦ by
    have := congrArg BitVec.toNat (of_decide_eq_true (eq64 hx).symm)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  have eq0 : ∀ j, (!CmpOp.eq.apply .W64 (lwk j (rootOf g.D (g.P 0))) (lwk j (rootOf g.D (g.P 1)))) = true → False := fun j hx ↦ by
    have := eq64 (not_eq hx)
    rw [hroot] at this
    exact absurd this (by simp)
  have q0 : ∀ {o lim f'}, QuietLeaf wRoots.S0 o lim = true → o + f' = depth m0 + 8 → True := fun _ _ ↦ trivial
  refine quiet_walk H hk hp (g := ghosts m0 vs) (bs := [(2624, 32), (2656, 32), (2720, 32), (672, 16), (720, 16)]) wRoots hrs hseen hpw hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun p hp' ↦ ?_)
    (fun _ h ↦ by cases h) rfl (by decide) ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨⟨8, [(2624, 2696)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (lt1 hl.2.1.1).elim⟩, ⟨8, [(2624, 2696)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (ne0 a0 b0 hl.2.1.1).elim⟩,
      ⟨8, [(2624, 2696), (672, 744)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (lt1 hl.2.1.1).elim⟩, ⟨8, [(2624, 2696), (672, 744)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (ne0 a1 b1 hl.2.1.1).elim⟩,
      ⟨8, [(2624, 2696), (672, 744)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (lt1 hl.2.1.1).elim⟩, ⟨8, [(2624, 2696), (672, 744)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (ne0 a2 b2 hl.2.1.1).elim⟩,
      ⟨8, [(2624, 2696), (672, 744), (2720, 2792)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (eq0 0 hl.2.1.1).elim⟩,
      ⟨8, [(2624, 2696), (672, 744), (2720, 2792)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (eq0 1 hl.2.1.1).elim⟩,
      ⟨8, [(2624, 2696), (672, 744), (2720, 2792)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ (eq0 2 hl.2.1.1).elim⟩,
      ⟨8, [(2624, 2696), (672, 744), (2720, 2792)], depth m0, by decide +kernel, by omega, fun st1 hl hr1 k1 f1 s1 ↦ ?_⟩, trivial⟩
  · simp only [atRoots, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h.rbp
    · exact h.r15
  · rcases List.mem_append.mp hw' with hw' | hw'
    · have z : ∀ {a : BitVec 64} {v : BitVec 64}, ByteWord st.data.dmem (a + BitVec.ofNat 64 (8 * 0)) 8 v → ByteWord st.data.dmem (a + BitVec.ofNat 64 0) 8 v := id
      have p0 : ∀ {r : Nat} {v : BitVec 64}, (atRoots.envAt k (ghosts m0 vs) st.data).base r = v → (Sym.ptr r 0).eval (atRoots.envAt k (ghosts m0 vs) st.data) = v := fun {r v} hb ↦ by
        show Env.base _ r + BitVec.ofInt 64 0 = v
        rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [p0 (base (i := 3) rfl), base (i := 0) rfl]; exact f0
      · rw [p0 (base (i := 4) rfl), base (i := 1) rfl]; exact f1
      · rw [p0 (base (i := 5) rfl), base (i := 2) rfl]; exact f2
      · rw [base (i := 0) rfl]; exact g0
      · rw [base (i := 1) rfl]; exact g1
      · rw [base (i := 2) rfl]; exact g2
      · rw [base (i := 3) rfl]; exact h0 0 (by decide)
      · rw [base (i := 3) rfl]; exact h0 1 (by decide)
      · rw [base (i := 3) rfl]; exact h0 2 (by decide)
      · rw [base (i := 4) rfl]; exact h1 0 (by decide)
      · rw [base (i := 4) rfl]; exact h1 1 (by decide)
      · rw [base (i := 4) rfl]; exact h1 2 (by decide)
      · rw [base (i := 5) rfl]; exact h2 0 (by decide)
      · rw [base (i := 5) rfl]; exact h2 1 (by decide)
      · rw [base (i := 5) rfl]; exact h2 2 (by decide)
      · rw [base (i := 6) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact .ofNat (tag_word h.transcript)
      · refine frame_in H hrs ?_
        rw [p0 (base (i := 6) rfl)]
        exact .of h.fixed.ps rfl
      · exact frame_in H hrs (.ofNat h.fixed.depth)
      · exact frame_in H hrs (.ofNat h.depth3)
    · refine run8_in H hrs (fun i hi ↦ ?_) w hw'
      interval_cases i
      exacts [.ofNat o0.1, .of o0.2.1 rfl, .ofNat o0.2.2, .ofNat o1.1, .of o1.2.1 rfl, .ofNat o1.2.2, .ofNat o2.1, .of o2.2.1 rfl, .ofNat o2.2.2]
  · simp only [atRoots, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · rw [base (i := 0) rfl]; exact al _
    · rw [base (i := 1) rfl]; exact al _
    · rw [base (i := 2) rfl]; exact al _
  have tw := fun {o v} (hx : hasWord atRoots wRoots.S9 0 (o + 8) v = true) ↦ tmpl_word H hrs hl (o := o) (v := v) hx
  have n64 : ∀ u, ((BitVec.ofNat 64 (B.outer u).cap).toNat = (B.outer u).cap) := fun u ↦ ofNat_word (h.built u).outer.cap.1
  have n65 : (BitVec.ofNat 64 (g.D + 1)).toNat = g.D + 1 := ofNat_word (by omega)
  have quiet : OwnSame (treesOf B g) st.data.dmem st1.data.dmem := fun b hb q hq ↦ s1 q (hk.own_stk H (List.mem_append_left _ (List.mem_append_left _ hb)) hq)
  have rg := fun {r v} (hx : wRoots.S9.reg r = some v) ↦ tmpl_reg hl hx
  refine cont st1 hl.2.2 ⟨k1, (rg (r := .rbp) (v := .var 25) (by decide +kernel)), rg (r := .r13) (v := .lit 576460752303423488) (by decide +kernel), h.fixed.keep f1 (by decide) quiet fun x hx ↦ List.mem_append_left _ hx,
    f1.word rfl (by decide) h.stored, f1.word rfl (by decide) h.rounds, fun u ↦ ?_, ?_, ?_⟩ ((rg (r := .rax) (v := .ptr 7 0) (by decide +kernel)).trans ?_) (rg (r := .rbx) (v := .var 37) (by decide +kernel))
    (rg (r := .r14) (v := .var 38) (by decide +kernel)) (rg (r := .r15) (v := .var 39) (by decide +kernel)) hr1
  · refine (h.built u).move ?_ quiet (tree_mem u)
    match u with
    | 0 => exact at_of_words (o := 2624) (h.built 0).outer (n64 0 ▸ tw (v := .var 28) (by decide +kernel)) (tw (v := .var 29) (by decide +kernel)) (by have := tw (o := 2640) (v := .var 30) (by decide +kernel); exact n65 ▸ this)
    | 1 => exact at_of_words (o := 2648) (h.built 1).outer (n64 1 ▸ tw (v := .var 31) (by decide +kernel)) (tw (v := .var 32) (by decide +kernel)) (by have := tw (o := 2664) (v := .var 33) (by decide +kernel); exact n65 ▸ this)
    | 2 => exact at_of_words (o := 2672) (h.built 2).outer (n64 2 ▸ tw (v := .var 34) (by decide +kernel)) (tw (v := .var 35) (by decide +kernel)) (by have := tw (o := 2688) (v := .var 36) (by decide +kernel); exact n65 ▸ this)
  · refine frame_es H (Nat.le_of_ble_eq_true rfl) fun e he m hm ↦ ?_
    have he : e < 3 := he
    rw [show [rootOf g.D (g.P 0), rootOf g.D (g.P 0), rootOf g.D (g.P 2)] = [rootOf g.D (g.P 0), rootOf g.D (g.P 1), rootOf g.D (g.P 2)] by rw [hroot]]
    interval_cases e <;> interval_cases m
    exacts [tw (v := .var 37) (by decide +kernel), tw (v := .var 38) (by decide +kernel), tw (v := .var 39) (by decide +kernel), tw (v := .var 40) (by decide +kernel), tw (v := .var 41) (by decide +kernel),
      tw (v := .var 42) (by decide +kernel), tw (v := .var 43) (by decide +kernel), tw (v := .var 44) (by decide +kernel), tw (v := .var 45) (by decide +kernel)]
  · exact quiet_transcript H (psIn g m0) hk h.transcript s1
  · show Env.base _ 7 + BitVec.ofInt 64 0 = _
    rw [base (i := 6) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-! ## The sends and the head of the first step -/

omit [Host] in
/-- **The walk starts**: the first and the third root are sent. -/
theorem start_run (sp0 : Sponge) : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 0) sp0 =
    some (⟨[rootOf g.D (g.P 0), rootOf g.D (g.P 0), rootOf g.D (g.P 2)], []⟩, ProverAsm.Statement.Transcript.observed (ProverAsm.Statement.Transcript.observed sp0 (rootOf g.D (g.P 0))) (rootOf g.D (g.P 2)),
      (rootOf g.D (g.P 0)).toBytes ++ (rootOf g.D (g.P 2)).toBytes) := by
  have e : gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 0 = (Script.sendList [rootOf g.D (g.P 0), rootOf g.D (g.P 2)]).bind fun _ ↦ .ret ⟨[rootOf g.D (g.P 0), rootOf g.D (g.P 0), rootOf g.D (g.P 2)], []⟩ := rfl
  rw [e, ProverAsm.Contract.Bus.transcriptRun_bind, ProverAsm.Bus.X64.Products.Children.sendList_run, Option.bind_some]
  simp only [transcriptRun, Option.map_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- The ghosts of a root's `add_scalar`: its limbs, and RBP. -/
def vRoot (x : E) (b : BitVec 64) (i : Nat) : BitVec 64 := if i = 23 then b else lwk (i - 20) x

omit [Host] in
theorem limbs_root (x : E) (b : BitVec 64) : ∀ j < 2, LimbsOf (root j) (vRoot x b) x := fun j hj ↦ limbsOf fun i hi ↦ by
  interval_cases j <;> interval_cases i <;> rfl

/-- **The head of the first step** (1344 to 1457), with both roots sent. -/
theorem enter (H : Home') (hp : Placed productsCode k) (hD : g.D < 60) (h0 : 0 < g.D) (hlen : g.D = LeanVM.log2Ceil (g.leaves 0).values.length) {pv : TranscriptTier.VecHdr} {sp : Sponge} {bytes : List UInt8}
    (h : Read' σ' lines B pv sp bytes st.data) (hst : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D 0) g.ps.sponge =
      some (⟨[rootOf g.D (g.P 0), rootOf g.D (g.P 0), rootOf g.D (g.P 2)], []⟩, sp, bytes)) (hvec : ByteWord st.data.dmem (gf m0 592) 8 (reg m0 .rdx + 240#64)) (hdx : reg st.data .rdx = reg m0 .rdx)
    (hpc : st.pc = Host.addrOf (k + 1344)) (hr : Reaches s0 st) : Eventually (step1 Host.exe) (At k 1457 (Step rt S σ T pool wp tb cell sc g m0 0)) st := by
  have hk := h.kept
  have rl : ∀ t, 16 * (g.leaves t).ones.length < 2 ^ 64 := fun t ↦ by
    obtain ⟨h1, -, h3, -⟩ := h.fixed.runs t
    have : (B.runs t).toNat ≠ 0 := fun e ↦ h1 (BitVec.eq_of_toNat_eq e)
    unfold NoWrap at h3
    omega
  let r0 := rootOf g.D (g.P 0)
  let r2 := rootOf g.D (g.P 2)
  let vs : List (BitVec 64) := [rspOf m0 - 8#64, reg m0 .rdx, lwk 0 r0, lwk 1 r0, lwk 2 r0, lwk 0 r0, lwk 1 r0, lwk 2 r0, lwk 0 r2, lwk 1 r2, lwk 2 r2, BitVec.ofNat 64 (g.leaves 0).values.length, BitVec.ofNat 64 g.D,
    BitVec.ofNat 64 (g.leaves 0).ones.length, BitVec.ofNat 64 (g.leaves 1).ones.length, BitVec.ofNat 64 (g.leaves 2).ones.length, B.runs 0, B.runs 1, B.runs 2]
  have hrs : atLast.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have hw1 := h.stored
  have hstl : (g.leaves 0).values.length < 2 ^ 64 := by have := wordOf_lt_pow st.data.dmem (gf m0 328) 8; rw [hw1.2] at this; exact this
  have esw : ∀ i < 9, ByteWord st.data.dmem (gf m0 (2720 + 8 * i)) 8 (ghosts m0 vs (20 + i)) := fun i hi ↦ by
    have := es_frame h.roots (e := i / 3) (m := i % 3) (show i / 3 < 3 by omega) (Nat.mod_lt _ (by decide))
    rw [show 24 * (i / 3) + 8 * (i % 3) = 8 * i by omega] at this
    interval_cases i <;> exact .of this rfl
  refine quiet_walk H hk hp (g := ghosts m0 vs) (bs := [(2720, 32), (2752, 32), (2944, 32), (2976, 32)]) wLast hrs (fun _ h ↦ by cases h) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) rfl (by decide) ⟨trivial, trivial, trivial⟩ hr
    ⟨⟨8, [(32, 40), (80, 88), (2880, 2888), (2296, 2304), (2592, 2600), (640, 648), (1712, 1720), (2608, 2616), (600, 608), (2920, 2928), (2888, 2896), (2600, 2608), (2896, 2904), (2928, 2936), (2904, 2912), (2944, 3016), (488, 512)],
        depth m0, by decide +kernel, by omega, fun st1 hl hr1 k1 f1 s1 ↦ ?_⟩,
      ⟨8, [(80, 88), (2944, 3016), (488, 512)], depth m0, by decide +kernel, by omega, fun _ hl _ _ _ _ ↦ ?_⟩, trivial⟩
  · simp only [atLast, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h.rbp
    · exact h.r13
    · exact hdx
  · rcases List.mem_append.mp hw' with hw' | hw'
    · exact run8_in H hrs esw w hw'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact frame_in H hrs (.ofNat h.stored)
      · exact frame_in H hrs (.ofNat h.fixed.depth)
      · exact frame_in H hrs (.ofNat (h.fixed.runLen 0))
      · exact frame_in H hrs (.ofNat (h.fixed.runLen 1))
      · exact frame_in H hrs (.ofNat (h.fixed.runLen 2))
      · exact frame_in H hrs (.of (h.fixed.runPtr 0) rfl)
      · exact frame_in H hrs (.of (h.fixed.runPtr 1) rfl)
      · exact frame_in H hrs (.of (h.fixed.runPtr 2) rfl)
      · exact frame_in H hrs (.of h.rounds rfl)
  swap
  · -- A tree with one stored leaf has no level.
    exfalso
    have := not_eq (show (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (g.leaves 0).values.length) (BitVec.ofNat 64 2)) = false from hl.2.1.1)
    rw [ult64, ofNat_word hstl, BitVec.toNat_ofNat] at this
    have h2 : (g.leaves 0).values.length < 2 := of_decide_eq_true this
    have : LeanVM.log2Ceil (g.leaves 0).values.length = 0 := by unfold LeanVM.log2Ceil LeanVM.bitLength; rw [ite_eq_left (by omega)]
    omega
  have tw := fun {o : Nat} {v : Sym} {n : Nat} (hx : hasWord atLast wLast.S0 0 (o + 8) v = true) (he : (v.eval (atLast.envAt k (ghosts m0 vs) st.data)).toNat = n) ↦ (he ▸ tmpl_word H hrs hl (o := o) (v := v) hx : FW m0 st1.data o n)
  have rg := fun {r v} (hx : wLast.S0.reg r = some v) ↦ tmpl_reg hl hx
  have hl0 : leftAt g.D 0 = g.D := rfl
  have quiet : OwnSame (treesOf B g) st.data.dmem st1.data.dmem := fun b hb q hq ↦ s1 q (hk.own_stk H (List.mem_append_left _ (List.mem_append_left _ hb)) hq)
  have fx := h.fixed.keep f1 (by decide) quiet fun x hx ↦ List.mem_append_left _ hx
  have bt := fun u ↦ (h.built u).keep (m' := st1.data) (by
    have := (f1.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    rwa [off, ← gf_add] at this) quiet (tree_mem u)
  have sh : ∀ t, (BinOp.shl.apply .W64 (BitVec.ofNat 64 (g.leaves t).ones.length) (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (16 * (g.leaves t).ones.length) := fun t ↦ shl4_ofNat _
  have fp : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (atLast.envAt k (ghosts m0 vs) st.data) = gf m0 o := fun o ↦ frame_ptr H hrs o
  refine .done _ ⟨hl.2.2, ⟨[r0, r0, r2], []⟩, sp, bytes, σ', lines, setProof B pv, ⟨8, 0⟩, {
    state := hst
    more := by rw [hl0]; omega
    walking := {
      kept := (kept_body H).mpr k1
      rbp := rg (r := .rbp) (v := .var 18) (by decide +kernel)
      fixed := ⟨fx.ps, fx.inTask, fx.depth, fx.result, fx.runLen, fx.runPtr, fx.runs⟩
      ends := {
        runBytes := fun t ↦ ?_
        runEnd := fun t ↦ ?_
        sponge := tw (v := .bin .add .W64 (.var 19) (.lit 8)) (by decide +kernel) (congrArg BitVec.toNat (add64 _ _))
        proof := ?_
        rounds := tw (v := .lit 384307168202282325) (by decide +kernel) rfl
        error1 := tw (v := .ptr 0 680) (by decide +kernel) (congrArg BitVec.toNat (fp 672))
        error2 := tw (v := .ptr 0 1480) (by decide +kernel) (congrArg BitVec.toNat (fp 1472)) }
      trees := fun u ↦ ⟨(bt u).outer, fun i hi ↦ ?_⟩
      transcript := quiet_transcript H (psIn g m0) hk h.transcript s1
      r13 := rg (r := .r13) (v := .lit 576460752303423488) (by decide +kernel) }
    r14 := rg (r := .r14) (v := .var 30) (by decide +kernel)
    r12 := (rg (r := .r12) (v := .bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 2))) (.lit 8)) (.lit 18446744073709551608)) (by decide +kernel)).trans ?_
    rounds := tw (v := .bin .sub .W64 (.bin .add .W64 (.var 30) (.bin .and .W32 (.un .trunc .W32 (.var 30)) (.lit 1))) (.var 30)) (by decide +kernel) ?_
    values := ⟨rfl, frame_es H (Nat.le_of_ble_eq_true rfl) fun e he m hm ↦ ?_⟩
    pointLen := ⟨by rw [hl0, Nat.sub_self]; rfl, rg (r := .rbx) (v := .lit 0) (by decide +kernel)⟩
    pointCap := ⟨tw (v := .lit 0) (by decide +kernel) rfl, le_rfl, by decide⟩
    pointPtr := ⟨tw (v := .lit 8) (by decide +kernel) rfl, by decide, by decide⟩
    point := ⟨show 8 + 24 * 0 ≤ 2 ^ 64 by decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩ }⟩
  · match t with
    | 0 => exact tw (o := 2904) (v := .bin .shl .W64 (.var 31) (.lit 4)) (by decide +kernel) ((congrArg BitVec.toNat (sh 0)).trans (ofNat_word (rl 0)))
    | 1 => exact tw (o := 2896) (v := .bin .shl .W64 (.var 32) (.lit 4)) (by decide +kernel) ((congrArg BitVec.toNat (sh 1)).trans (ofNat_word (rl 1)))
    | 2 => exact tw (o := 2888) (v := .bin .shl .W64 (.var 33) (.lit 4)) (by decide +kernel) ((congrArg BitVec.toNat (sh 2)).trans (ofNat_word (rl 2)))
  · match t with
    | 0 => exact tw (o := 2928) (v := .bin .add .W64 (.bin .shl .W64 (.var 31) (.lit 4)) (.var 34)) (by decide +kernel) (congrArg BitVec.toNat (((congrArg (BinOp.add.apply .W64 · (B.runs 0)) (sh 0)).trans (add64 _ _)).trans (BitVec.add_comm _ _)))
    | 1 => exact tw (o := 2600) (v := .bin .add .W64 (.var 35) (.bin .shl .W64 (.var 32) (.lit 4))) (by decide +kernel) (congrArg BitVec.toNat ((congrArg (BinOp.add.apply .W64 (B.runs 1)) (sh 1)).trans (add64 _ _)))
    | 2 => exact tw (o := 2920) (v := .bin .add .W64 (.bin .shl .W64 (.var 33) (.lit 4)) (.var 36)) (by decide +kernel) (congrArg BitVec.toNat (((congrArg (BinOp.add.apply .W64 · (B.runs 2)) (sh 2)).trans (add64 _ _)).trans (BitVec.add_comm _ _)))
  · exact f1.word rfl (by decide) hvec.word
  · obtain ⟨xs, x1, x2, x3⟩ := (bt u).levels i hi
    exact ⟨xs, x1, x2, fun hlt ↦ x3 (by rw [hl0] at hlt; omega)⟩
  · show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 g.D) (BinOp.mul.apply .W64 (BitVec.ofNat 64 g.D) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551608) = _
    rw [hl0]
    simp only [add64, mul64, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · show (BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 g.D) (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 g.D)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 g.D)).toNat = _
    rw [Begin.and32 (by omega) (by decide), add64, ← BitVec.ofNat_add, Begin.sub_ofNat (by omega), hl0, Nat.and_one_is_mod, ofNat_word (by omega)]
  · have he : e < 3 := he
    interval_cases e <;> interval_cases m
    exacts [tw (o := 2944) (v := .var 20) (by decide +kernel) rfl, tw (o := 2952) (v := .var 21) (by decide +kernel) rfl, tw (o := 2960) (v := .var 22) (by decide +kernel) rfl, tw (o := 2968) (v := .var 23) (by decide +kernel) rfl,
      tw (o := 2976) (v := .var 24) (by decide +kernel) rfl, tw (o := 2984) (v := .var 25) (by decide +kernel) rfl, tw (o := 2992) (v := .var 26) (by decide +kernel) rfl, tw (o := 3000) (v := .var 27) (by decide +kernel) rfl,
      tw (o := 3008) (v := .var 28) (by decide +kernel) rfl]

end

/-- **The two roots of `prove_products_with`**: from the trees' levels to the head of the first step, or a refused growth of the proof. It is the part `Parts.root`. -/
public theorem root_part [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat}
    (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (h0 : 0 < g.D) (hp : Placed productsCode k) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (hres : ReserveFull AllocAbort rt Sr) (hSr : Sr + 3184 ≤ S) :
    Part k 1207 (Root rt S σ T pool wp tb cell sc g m0) fun st ↦ At k 1457 (Step rt S σ T pool wp tb cell sc g m0 0) st := by
  rintro m ⟨σ', lines, B, h⟩
  have H := home_of hC (by omega)
  have hps := psIn g m0
  have hdp := Begin.depth_lt H hC
  have Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := (ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩).sub fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hrc : TranscriptTier.RcAt m0.dmem := hC.pre.2.2.2.2.2.2.2.2.1.2.2
  have hpl := hC.proof
  have stop : ∀ c st', Reaches ⟨m, Host.addrOf (k + 1207)⟩ c → c.pc = Kraken.label! TranscriptTier.reserveSym → Reaches c st' → AllocAbort st' →
      At k 1457 (Step rt S σ T pool wp tb cell sc g m0 0) st' ∨ ProductsRefused k ⟨m, Host.addrOf (k + 1207)⟩ st' := fun c st' h1 h2 h3 h4 ↦ .inr (refused_sub (.head _) h1 h2 h3 h4)
  refine read_roots H hC.root hp hdp h rfl (Reaches.refl _) fun st1 hpc1 R1 ax bx r14 r15 hr1 ↦ ?_
  -- the first root
  refine site_step (p := root 0) (v := vRoot (rootOf g.D (g.P 0)) (rspOf m0 - 8#64)) H hps hp hD hDS Rc hrc hres hSr (root_ok 0 (by decide)) (limbs_root _ _ 0 (by decide)) R1.kept hpc1 hr1 R1.transcript
    (by rw [List.append_nil]; omega) ⟨.of R1.fixed.ps rfl, fun _ h ↦ by cases h⟩ (fun r hr ↦ ?_) ax (fun h ↦ by cases h) stop fun st2 σ2 pv2 h2 ↦ ?_
  · simp only [root, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [bx, r14, r15, R1.r13, R1.rbp]
  have R2 := R1.keep h2.kept ((h2.regs (.rbp, .var 23) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans R1.rbp.symm) ((h2.regs (.r13, c59) (.tail _ (.tail _ (.tail _ (.head _))))).trans R1.r13.symm) h2.since.frame (by decide) (by have := h2.since.blocks; rwa [List.append_nil] at this) h2.transcript
  -- the third root's limbs
  have es := fun m (hm : m < 3) ↦ es_frame R2.roots (e := 2) (m := m) (show 2 < 3 by decide) hm
  have hrs : atThird.regions (ghosts m0 [rspOf m0 - 8#64, reg m0 .rdx, lwk 0 (rootOf g.D (g.P 2)), lwk 1 (rootOf g.D (g.P 2)), lwk 2 (rootOf g.D (g.P 2))]) = frameReg m0 :: [] := rfl
  refine quiet_walk H R2.kept hp (bs := []) wThird hrs (fun _ h ↦ by cases h) .nil h2.pc (fun p hp' ↦ ?_) (run8_in H hrs fun i hi ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) rfl rfl
    ⟨trivial, trivial⟩ h2.reach ⟨⟨8, [], depth m0, by decide +kernel, by omega, fun st3 hl hr3 k3 f3 s3 ↦ ?_⟩, trivial⟩
  · simp only [atThird, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact (R2.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact R2.rbp
    · exact R2.r13
    · exact h2.out
  · interval_cases i
    exacts [.of (es 0 (by decide)) rfl, .of (es 1 (by decide)) rfl, .of (es 2 (by decide)) rfl]
  have rg := fun {r v} (hx : wThird.S0.reg r = some v) ↦ tmpl_reg hl hx
  have R3 := R2.keep k3 ((rg (r := .rbp) (v := .var 18) (by decide +kernel)).trans R2.rbp.symm) ((rg (r := .r13) (v := .lit 576460752303423488) (by decide +kernel)).trans R2.r13.symm) f3 (by decide)
    (fun b hb q hq ↦ s3 q (R2.kept.own_stk H (List.mem_append_left _ (List.mem_append_left _ hb)) hq)) (quiet_transcript H hps R2.kept R2.transcript s3)
  refine site_step (p := root 1) (v := vRoot (rootOf g.D (g.P 2)) (rspOf m0 - 8#64)) H hps hp hD hDS Rc hrc hres hSr (root_ok 1 (by decide)) (limbs_root _ _ 1 (by decide)) R3.kept hl.2.2 hr3 R3.transcript
    (by
      have : (rootOf g.D (g.P 0)).toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
      simp only [List.length_append, List.length_nil, this]
      omega) ⟨.of R3.fixed.ps rfl, fun _ h ↦ by cases h⟩ (fun r hr ↦ ?_) (rg (r := .rcx) (v := .var 19) (by decide +kernel))
    (fun _ ↦ ByteWord.keep h2.vec f3 rfl (by decide)) stop fun st4 σ4 pv4 h4 ↦ ?_
  · simp only [root, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [rg (r := .r15) (v := .var 20) (by decide +kernel), rg (r := .rbx) (v := .var 21) (by decide +kernel), rg (r := .r14) (v := .var 22) (by decide +kernel), R3.r13, R3.rbp]
  have R4 := R3.keep h4.kept ((h4.regs (.rbp, .var 23) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans R3.rbp.symm) ((h4.regs (.r13, c59) (.tail _ (.tail _ (.tail _ (.head _))))).trans R3.r13.symm) h4.since.frame (by decide) (by have := h4.since.blocks; rwa [List.append_nil] at this) h4.transcript
  exact (enter H hp hdp h0 hC.pre.2.2.2.2.2.2.2.1 R4 (start_run _) h4.vec h4.out h4.pc h4.reach).mono fun _ ↦ .inl

#guard_axioms root_part

end ProverAsm.Bus.X64.Products.Roots
