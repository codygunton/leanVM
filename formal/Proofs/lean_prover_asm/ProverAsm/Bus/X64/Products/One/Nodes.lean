module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.One.Walks
import all ProverAsm.Bus.X64.Products.One.Walks
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Push.Site
import ProverAsm.Bus.X64.Products.Push.Walks
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Model.Gkr.Products.Build
import ProverAsm.Model.Gkr.Products.Levels
import NativeProver.Transcript.Bytes
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A step of one level: its six nodes (1485 to 1564) and their sends

- `Pair`: a tree's two nodes in memory. The right one is the constant one where the level stores one node.
- `NodesAt`: words of the frame that have limbs of nodes.
- `pick`, `load`: a tree's two nodes go to the frame and to registers. `send_node`: a node is sent (an inlined `add_scalar`).
-/

namespace ProverAsm.Bus.X64.Products.One

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Bus.X64.Products.Push ProverAsm.Bus.X64.Products.Roots
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack rcSize RcAt VecHdr psSize)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Products.Begin (eq64 ult64 not_eq add64 ofNat_word)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the step writes before its last directives. -/
def stepL : List (Nat × Nat) := [(40, 64), (96, 104), (128, 136), (160, 168), (224, 232), (304, 312), (336, 344), (352, 368), (384, 400), (464, 472), (496, 504), (512, 520), (576, 592), (672, 696), (1440, 1448), (2816, 2840), (2944, 3016)]

/-- **A tree's two nodes** `l` and `r` at `p` and `q`, which are 24 bytes each, and none of them the `ProverState`'s. -/
structure Pair (S : Nat) (m0 : MachineData) (p q : BitVec 64) (l r : E) (d : DataMem) : Prop where
  left : Seen S m0 d (p, 24)
  right : Seen S m0 d (q, 24)
  apart : Apart p 24 q 24
  offL : Apart p 24 (reg m0 .rdx) 8
  offR : Apart q 24 (reg m0 .rdx) 8
  wordsL : ∀ m < 3, ByteWord d (p + BitVec.ofNat 64 (8 * m)) 8 (lwk m l)
  wordsR : ∀ m < 3, ByteWord d (q + BitVec.ofNat 64 (8 * m)) 8 (lwk m r)

/-- **The words `ws` of the frame have limbs of the nodes `nd`**: an offset, a node, a limb. -/
def NodesAt (m0 : MachineData) (nd : Nat → E) (ws : List (Nat × Nat × Nat)) (d : DataMem) : Prop := ∀ w ∈ ws, ByteWord d (gf m0 w.1) 8 (lwk w.2.2 (nd w.2.1))

/-- The two children of the root of the tree `t`. -/
def child (g : ProductsArgs) (e : Nat) : E := ((layersOf g ⟨e / 2 % 3, Nat.mod_lt _ (by decide)⟩).getD (g.D - 1) #[]).getD (e % 2) 0

/-- The values of the ghosts at the send of the node `e`. -/
def sendV (nd : Nat → E) (b x : BitVec 64) (e i : Nat) : BitVec 64 :=
  if i = 23 then b else if i = 26 then lwk 0 (nd 1) else if i = 27 then x else if i = 28 then lwk 1 (nd 1) else if i = 29 then lwk 1 (nd 3) else lwk (i - 20) (nd e)

/-- **The registers between two sends**: three limbs of nodes, and R12. -/
structure Between6 (nd : Nat → E) (x : BitVec 64) (m : MachineData) : Prop where
  rbx : reg m .rbx = lwk 0 (nd 1)
  r14 : reg m .r14 = lwk 1 (nd 1)
  r15 : reg m .r15 = lwk 1 (nd 3)
  r12 : reg m .r12 = x

end

/-- All words of nodes. -/
def allWs : List (Nat × Nat × Nat) := nodeWs 0 ++ nodeWs 1 ++ nodeWs 2

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {l2 : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {nd : Nat → E}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps stepL (treesOf B g) h0 lines
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
theorem NodesAt.keep {ws : List (Nat × Nat × Nat)} {L : List (Nat × Nat)} {d d' : DataMem} (h : NodesAt m0 nd ws d) (hf : FrSame m0 L d d') (hc : (ws.all fun w ↦ clear L w.1 && Nat.ble (w.1 + 8) 3072) = true) : NodesAt m0 nd ws d' := fun w hw ↦ by
  have := List.all_eq_true.mp hc w hw
  simp only [Bool.and_eq_true] at this
  exact ByteWord.keep (h w hw) hf this.1 (Nat.le_of_ble_eq_true this.2)

omit [Host] in
theorem one_words : ∀ m < 3, ∀ i < 8, (wordsLE [1, 0, 0])[8 * m + i]? = some (Sym.byteOf (lwk m (1 : E)) i) := by decide +kernel

section
variable (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
  (Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])])) (hT : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])])
include H hp Ro hT

/-- **A tree's level of two nodes is picked**: RAX has the left node's address, RCX the right one's. -/
theorem pick {t : Fin 3} {i' : Nat} (hD : g.D % 2 = 1) (hsz : (g.P t).size = 2 ^ g.D) (P : Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data) (tree : TreeAt g m0 B (2624 + 24 * t.val) g.D t st.data)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (24 * g.D - 8)) (hD60 : g.D < 60) {S0 S1 : SState}
    (hw : run productsCode jumpTargets cuts (atPick t.val).i (atPick t.val).S = some [⟨[(.not (.cmp .eq .W64 (.var 24) (.lit 1)), true), (.not (.cmp .eq .W64 (.var 24) (.lit 2)), true)], S0, .at 8764⟩,
      ⟨[(.not (.cmp .eq .W64 (.var 24) (.lit 1)), false), (.not (.cmp .eq .W64 (.var 24) (.lit 2)), true)], S0, .at i'⟩, ⟨[(.not (.cmp .eq .W64 (.var 24) (.lit 2)), false)], S1, .at i'⟩])
    (hok : (PathLeaf S0 8 [] stepL && PathLeaf S1 8 [] stepL && [S0, S1].all fun S ↦ sameRegs (atPick t.val) S [.rbx, .r12, .r14, .r15] && decide (S.reg .rax = some (.ptr 2 0))) = true)
    (hcx : S0.reg .rcx = some (.label oneL) ∧ S1.reg .rcx = some (.ptr 2 24)) (hpc : st.pc = Host.addrOf (k + (atPick t.val).i)) (hs : Reaches s0 st)
    (cont : ∀ st' p q, st'.pc = Host.addrOf (k + i') → Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → reg st'.data .rax = p → reg st'.data .rcx = q →
      Pair S m0 p q (child g (2 * t.val)) (child g (2 * t.val + 1)) st'.data.dmem → (∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hok
  obtain ⟨⟨o0, o1⟩, ⟨r0, a0⟩, r1, a1⟩ := hok
  have hin : ∀ x ∈ B.treeBlocks g t, x ∈ treesOf B g ++ pv.block 1 ++ l2 := fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ (tree_mem t x hx))
  obtain ⟨xs, x1, x2, x3⟩ := tree.levels (g.D - 1) (by omega)
  obtain ⟨y1, y2, y3⟩ := x3 (by omega) (.inl (by omega))
  have hsz2 : ((layersOf g t).getD (g.D - 1) #[]).size = 2 := by
    rw [layersOf, ProverAsm.Model.Gkr.getD_treeLayers _ _ _ (by omega), ProverAsm.Model.Gkr.size_treeLevel_pow hsz (by omega), show g.D - (g.D - 1) = 1 by omega, Nat.pow_one]
  rw [hsz2] at y2 y3
  have c1 := tree.outer.le
  have c2 := x1.le
  let a := (B.outer t).ptr + BitVec.ofNat 64 (24 * (g.D - 1))
  let p := (B.level t (g.D - 1)).ptr
  have b1 : ((B.outer t).ptr, 24 * (B.outer t).cap) ∈ B.treeBlocks g t := List.mem_append_left _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self)
  have b2 : (p, 24 * (B.level t (g.D - 1)).cap) ∈ B.treeBlocks g t := List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.D - 1, List.mem_range.mpr (by omega), by
    rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self⟩)
  have q1 := hin _ b1
  have q2 := hin _ b2
  have sa : Seen S m0 st.data.dmem (a, 24) := (own_seen H P.kept q1).part (by simp only; omega) (by decide)
  have sp' : Seen S m0 st.data.dmem (p, 24) := by
    have := (own_seen H P.kept q2).part (o := 0) (k := 24) (by simp only; omega) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have n1 := own_live P.kept q1
  have n2 := own_live P.kept q2
  have i1 : ∀ q, InRange a 24 q → InRange (B.outer t).ptr (24 * (B.outer t).cap) q := fun q hq ↦ by
    have e : a.toNat = (B.outer t).ptr.toNat + 24 * (g.D - 1) := toNat_add_ofNat _ _ (by have := n1.2.2.2.2.2; simp only at this; omega)
    have := (inRange_iff sa.noWrap).mp hq
    exact (inRange_iff n1.2.1).mpr (by simp only at this ⊢; omega)
  have i2 : ∀ q, InRange p 24 q → InRange p (24 * (B.level t (g.D - 1)).cap) q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by omega)
  let c : BitVec 64 := (Kraken.label! oneL).toBitVec
  have cmem : (c, 24) ∈ tableRegions [(oneL, wordsLE [1, 0, 0])] := List.mem_singleton_self _
  have cnow := fun q (hq : InRange c 24 q) ↦ Ro.now H P.kept ⟨_, cmem, hq⟩
  have ctab := hT _ (List.mem_singleton_self _)
  have sc' : Seen S m0 st.data.dmem (c, 24) := ⟨Nat.zero_lt_succ 23, (Ro.off _ cmem).1, fun i hi ↦ (cnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (cnow q hq).2.2.2.2.2⟩
  have cw : ∀ m < 3, ByteWord st.data.dmem (c + BitVec.ofNat 64 (8 * m)) 8 (lwk m (1 : E)) := fun m hm i hi ↦ by
    have hlt : 8 * m + i < (wordsLE [1, 0, 0]).length := by show _ < 24; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, (cnow _ (inRange_lt' (by omega))).1]
    refine (ctab.1.1 (8 * m + i) hlt).trans ?_
    rw [← List.getElem?_eq_getElem]
    exact one_words m hm i hi
  have hps := (psIn g m0).state
  have sps : Seen S m0 st.data.dmem (reg m0 .rdx, 288) := rw_seen H P.kept hps (Nat.succ_pos _)
  have sps8 : NoWrap (reg m0 .rdx) 8 := by have := sps.noWrap; unfold NoWrap at this ⊢; simp only at this; omega
  have ps8 : ∀ q, InRange (reg m0 .rdx) 8 q → InRegions (Kit.written g m0) q := fun q hq ↦ ⟨_, hps, Nat.lt_of_lt_of_le hq (show 8 ≤ 288 by decide)⟩
  have offp : ∀ {r : BitVec 64}, Seen S m0 st.data.dmem (r, 24) → (∀ q, InRange r 24 q → InRange p (24 * (B.level t (g.D - 1)).cap) q) → Apart r 24 (reg m0 .rdx) 8 := fun s hi ↦
    ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) s.noWrap sps8 fun q h1 h2 ↦ P.kept.own_rw H q2 (hi q h1) (ps8 q h2)
  have apc : Apart p 24 c 24 := ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) sp'.noWrap sc'.noWrap fun q h1 h2 ↦ ro_own P.kept Ro q2 ⟨_, cmem, h2⟩ (i2 q h1)
  have hl : xs.length < 2 ^ 64 := by omega
  let vs : List (BitVec 64) := [a, p, c, BitVec.ofNat 64 (24 * g.D - 8), (B.outer t).ptr, 0, BitVec.ofNat 64 xs.length]
  have hrs : (atPick t.val).regions (ghosts m0 vs) = frameReg m0 :: [(a, 24), (p, 24), (c, 24)] := rfl
  have e1 : ((atPick t.val).envAt k (ghosts m0 vs) st.data).base 1 = a := base_at (i := 0) hrs rfl
  have e2 : ((atPick t.val).envAt k (ghosts m0 vs) st.data).base 2 = p := base_at (i := 1) hrs rfl
  have e3 : ((atPick t.val).envAt k (ghosts m0 vs) st.data).base 3 = c := base_at (i := 2) hrs rfl
  have p2 : ∀ o : Nat, (Sym.ptr 2 (o : Int)).eval ((atPick t.val).envAt k (ghosts m0 vs) st.data) = p + BitVec.ofNat 64 o := fun o ↦ by
    show Env.base _ 2 + BitVec.ofInt 64 _ = _
    rw [e2, BitVec.ofInt_natCast]
  have p20 : (Sym.ptr 2 0).eval ((atPick t.val).envAt k (ghosts m0 vs) st.data) = p := (p2 0).trans (BitVec.add_zero _)
  have hout := at_words tree.outer
  have ht3 := t.isLt
  have hregs : ∀ p ∈ (atPick t.val).regs, reg st.data p.1 = p.2.eval ((atPick t.val).envAt k (ghosts m0 vs) st.data) := fun p hp' ↦ by
    simp only [atPick, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h12
  have lz : ∀ {n : Nat} {b : Bool}, n < 2 ^ 64 → (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 n)) = b → (xs.length = n ↔ b = false) := fun {n b} hn h ↦ by
    have : (!b) = decide (xs.length = n) := (eq64 (not_eq h)).trans (decide_eq_decide.mpr (by rw [← BitVec.toNat_inj, ofNat_word hl, ofNat_word hn]))
    constructor
    · intro e; rw [e] at this; simpa using this
    · intro e; rw [e] at this; exact of_decide_eq_true this.symm
  have v : ∀ s < 2, child g (2 * t.val + s) = xs.getD s 1 := fun s hs' ↦ by
    have e : (⟨(2 * t.val + s) / 2 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = t := Fin.ext (by show (2 * t.val + s) / 2 % 3 = t.val; omega)
    unfold child
    rw [e, show (2 * t.val + s) % 2 = s by omega]
    exact y3 s hs'
  have vl : child g (2 * t.val) = xs.getD 0 0 := (v 0 (by decide)).trans (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
  have wl : ∀ m < 3, ByteWord st.data.dmem (p + BitVec.ofNat 64 (8 * m)) 8 (lwk m (child g (2 * t.val))) := fun m hm ↦ by
    have := esAt_words x2 (e := 0) (m := m) (by omega) hm
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [vl]; exact .of this rfl
  have keepP : ∀ {st1 : MachineState} {q : BitVec 64} {r : E}, Pair S m0 p q (child g (2 * t.val)) r st.data.dmem → (∀ x, ¬ scratchRet m0 S x → st1.data.dmem.get? x = st.data.dmem.get? x) → Pair S m0 p q (child g (2 * t.val)) r st1.data.dmem := fun {st1 q r} h s1 ↦
    ⟨h.left.keep fun x hx ↦ s1 x (h.left.stack x hx), h.right.keep fun x hx ↦ s1 x (h.right.stack x hx), h.apart, h.offL, h.offR,
      fun m hm i hi ↦ (s1 _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.left.stack _ (inRange_lt' (by simp only; omega)))).trans (h.wordsL m hm i hi),
      fun m hm i hi ↦ (s1 _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.right.stack _ (inRange_lt' (by simp only; omega)))).trans (h.wordsR m hm i hi)⟩
  refine P.run H (psIn g m0) hp hw hrs (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_pair.mpr apc)) hpc hregs (fun w hw' ↦ ?_) (fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact e3) (fun q hq ↦ ?_) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial, trivial⟩ hs ⟨⟨8, [], depth m0, o0, by omega, fun st1 hl1 _ _ _ _ ↦ ?_⟩, ⟨8, [], depth m0, o0, by omega, fun st1 hl1 hs1 P1 f1 s1 ↦ ?_⟩,
      ⟨8, [], depth m0, o1, by omega, fun st1 hl1 hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [sa, sp', sc']
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) sa.noWrap sp'.noWrap fun q h4 h5 ↦ ?_
      have e := own_eq P.kept q1 q2 (i1 q h4) (i2 q h5)
      have h6 := List.nodup_append.mp ((trees_nodup (g := g) (by rw [← List.append_assoc]; exact own_nodup P.kept)).1 t)
      exact h6.2.2 _ (by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self) _ (List.mem_flatMap.mpr ⟨g.D - 1, List.mem_range.mpr (by omega), by
        rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self⟩) e
    · exact ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) sa.noWrap sc'.noWrap fun q h1 h2 ↦ ro_own P.kept Ro q1 ⟨_, cmem, h2⟩ (i1 q h1)
  · simp only [atPick, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [e1, p20]
      exact .of (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt x1.ptr) rfl
    · rw [e1]; exact .ofNat (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt x1.len)
    · refine frame_in H hrs (o := outAt t.val) ?_
      have := hout.2.1
      rw [show 2624 + 24 * t.val + 8 = outAt t.val by unfold outAt; omega] at this
      exact .of this rfl
  · rw [List.mem_singleton.mp hq]
    show BinOp.add.apply .W64 (B.outer t).ptr (BitVec.ofNat 64 (24 * g.D - 8)) = Env.base _ 1 + BitVec.ofInt 64 16
    rw [e1, add64, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl]
    show _ = (B.outer t).ptr + BitVec.ofNat 64 (24 * (g.D - 1)) + _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · have h1 := (lz (by decide) hl1.2.1.1).not.mpr (by decide)
    have h2 := (lz (by decide) hl1.2.1.2.1).not.mpr (by decide)
    omega
  · have h1 := (lz (by decide) hl1.2.1.1).mpr rfl
    have vr : child g (2 * t.val + 1) = 1 := (v 1 (by decide)).trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    refine cont st1 p c hl1.2.2 P1 f1 ((tmpl_reg hl1 a0).trans p20) (tmpl_reg hl1 hcx.1) (keepP ⟨sp', sc', apc, offp sp' i2, ?_, wl, fun m hm ↦ by rw [vr]; exact cw m hm⟩ s1)
      (fun r hr ↦ same_reg hregs hl1 r0 hr) hs1
    refine ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.succ_pos _) (Nat.succ_pos _) sc'.noWrap sps8 fun q h1 h2 ↦ ?_
    obtain ⟨r, hr, hq⟩ := ps8 q h2
    exact (Ro.free q ⟨_, cmem, h1⟩).2.1 ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hq⟩
  · have h1 := (lz (by decide) hl1.2.1.1).mpr rfl
    have s24 : Seen S m0 st.data.dmem (p + BitVec.ofNat 64 24, 24) := (own_seen H P.kept q2).part (by simp only; omega) (by decide)
    have e24 : (p + BitVec.ofNat 64 24).toNat = p.toNat + 24 := toNat_add_ofNat _ _ (by have := n2.2.2.2.2.2; simp only at this; omega)
    have i24 : ∀ q, InRange (p + BitVec.ofNat 64 24) 24 q → InRange p (24 * (B.level t (g.D - 1)).cap) q := fun q hq ↦ by
      have := (inRange_iff s24.noWrap).mp hq
      exact (inRange_iff n2.2.1).mpr (by simp only at this ⊢; omega)
    have vr : child g (2 * t.val + 1) = xs.getD 1 0 := (v 1 (by decide)).trans (by rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
    refine cont st1 p (p + BitVec.ofNat 64 24) hl1.2.2 P1 f1 ((tmpl_reg hl1 a1).trans p20) ((tmpl_reg hl1 hcx.2).trans (p2 24))
      (keepP ⟨sp', s24, .inl (by rw [e24]), offp sp' i2, offp s24 i24, wl, fun m hm ↦ ?_⟩ s1) (fun r hr ↦ same_reg hregs hl1 r1 hr) hs1
    have := esAt_words x2 (e := 1) (m := m) (by omega) hm
    rw [vr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .of this rfl

omit Ro hT in
/-- **A tree's nodes are loaded.** -/
theorem load {t i' : Nat} (ht : t < 3) {p q : BitVec 64} (P : Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data) (hpq : Pair S m0 p q (nd (2 * t)) (nd (2 * t + 1)) st.data.dmem) (hax : reg st.data .rax = p) (hcx : reg st.data .rcx = q)
    (h0 : 0 < g.D) (hD60 : g.D < 60) (hps : FW m0 st.data 64 (reg m0 .rdx).toNat) (h128 : FW m0 st.data 128 (g.D - 1)) (hnum : t < 2 → FW m0 st.data (2664 + 24 * t) (g.D + 1)) {lv : List Leaf} {G : SState}
    (hw : run productsCode jumpTargets cuts (atLoad t).i (atLoad t).S = some lv)
    (hlv : ∀ lf ∈ lv, (∃ cs, lf = ⟨cs, G, .at i'⟩) ∨ lf.conds = [(.not (.cmp .ult .W64 (.var 24) (.var 25)), true)] ∧ PathLeaf lf.S 8 [] stepL = true ∧ lf.stop = .at 8932 ∧ t < 2)
    {lim : List (Nat × Nat)} (ok : (PathLeaf G 8 lim stepL && (nodeWs t).all fun w ↦ hasWord (atLoad t) G 0 (w.1 + 8) (.var (30 + (3 * (w.2.1 - 2 * t) + w.2.2)))) = true) (hpc : st.pc = Host.addrOf (k + (atLoad t).i)) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i') → Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st'.data → FrSame m0 lim st.data.dmem st'.data.dmem → NodesAt m0 nd (nodeWs t) st'.data.dmem →
      (∀ r i m, i < 2 → m < 3 → G.reg r = some (.var (30 + (3 * i + m))) → reg st'.data r = lwk m (nd (2 * t + i))) → (∀ r, G.reg r = some (.reg r) → reg st'.data r = reg st.data r) → (G.reg .rdx = some (.ptr 3 0) → reg st'.data .rdx = reg m0 .rdx) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  let vs : List (BitVec 64) := [p, q, reg m0 .rdx, 0, 0, 0, BitVec.ofNat 64 (g.D - 1), BitVec.ofNat 64 (g.D + 1), 0, 0, 0, 0] ++ (List.range 6).map fun j ↦ lwk (j % 3) (nd (2 * t + j / 3))
  have hv : ∀ i < 2, ∀ m < 3, ghosts m0 vs (30 + (3 * i + m)) = lwk m (nd (2 * t + i)) := fun i hi m hm ↦ by interval_cases i <;> interval_cases m <;> rfl
  have hrs : (atLoad t).regions (ghosts m0 vs) = frameReg m0 :: [(p, 24), (q, 24), (reg m0 .rdx, 8)] := rfl
  have e1 : ((atLoad t).envAt k (ghosts m0 vs) st.data).base 1 = p := base_at (i := 0) hrs rfl
  have e2 : ((atLoad t).envAt k (ghosts m0 vs) st.data).base 2 = q := base_at (i := 1) hrs rfl
  have e3 : ((atLoad t).envAt k (ghosts m0 vs) st.data).base 3 = reg m0 .rdx := base_at (i := 2) hrs rfl
  have pz : ∀ {r : Nat} {v : BitVec 64}, ((atLoad t).envAt k (ghosts m0 vs) st.data).base r = v → (Sym.ptr r 0).eval ((atLoad t).envAt k (ghosts m0 vs) st.data) = v := fun {r v} h ↦ by
    show Env.base _ r + BitVec.ofInt 64 0 = v
    rw [h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hpss : Seen S m0 st.data.dmem (reg m0 .rdx, 8) := by
    have s0 : Seen S m0 st.data.dmem (reg m0 .rdx, 288) := rw_seen H P.kept (psIn g m0).state (Nat.succ_pos _)
    have := s0.part (o := 0) (k := 8) (by simp only; omega) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine P.run H (psIn g m0) hp hw hrs (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_pair.mpr hpq.offR)) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (bounds_ok H hrs (bs := [(576, 16), (384, 16), (352, 16)]) (by decide)) (allOf_of_forall fun lf hlf ↦ ?_) hs (allOf_of_forall fun lf hlf ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hpq.left, hpq.right, hpss]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hpq.apart, hpq.offL]
  · simp only [atLoad, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact hax.trans (pz e1).symm
    · exact hcx.trans (pz e2).symm
  · rcases List.mem_append.mp hw' with hw' | hw'
    · rcases List.mem_append.mp hw' with hw' | hw'
      · rcases List.mem_append.mp hw' with hw' | hw'
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw'
          rw [e1, show (Sym.var (30 + m)).eval _ = lwk m (nd (2 * t)) by have := hv 0 (by decide) m (List.mem_range.mp hm); rwa [Nat.mul_zero, Nat.zero_add] at this]
          exact hpq.wordsL m (List.mem_range.mp hm)
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw'
          rw [e2, show (Sym.var (33 + m)).eval _ = lwk m (nd (2 * t + 1)) by have := hv 1 (by decide) m (List.mem_range.mp hm); rwa [show 30 + (3 * 1 + m) = 33 + m by omega] at this]
          exact hpq.wordsR m (List.mem_range.mp hm)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl
        · rw [e3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact .ofNat (tag_word P.tr)
        · exact frame_in H hrs (.of hps (congrArg BitVec.toNat (pz e3)))
        · exact frame_in H hrs (.ofNat h128)
    · split at hw'
      · rename_i h
        rw [List.mem_singleton.mp hw']
        exact frame_in H hrs (.ofNat (hnum h))
      · cases hw'
  · rcases hlv lf hlf with ⟨cs, rfl⟩ | ⟨-, -, h3, -⟩
    · trivial
    · rw [h3]; trivial
  · rcases hlv lf hlf with ⟨cs, rfl⟩ | ⟨h1, h2, h3, -⟩
    · refine ⟨8, lim, depth m0, o1, by omega, fun st1 hl1 hs1 P1 f1 s1 ↦ cont st1 hl1.2.2 P1 f1 (fun w hw' ↦ ?_) (fun r i m hi hm h ↦ (tmpl_reg hl1 h).trans (hv i hi m hm)) (fun r h ↦ tmpl_reg hl1 h) (fun h ↦ (tmpl_reg hl1 h).trans (pz e3)) hs1⟩
      have w1 := tmpl_word H hrs hl1 (List.all_eq_true.mp o2 w hw')
      have hr : w.2.1 - 2 * t < 2 ∧ w.2.2 < 3 ∧ 2 * t ≤ w.2.1 := by
        clear * - hw' ht
        interval_cases t <;> revert w <;> decide
      have := hv _ hr.1 _ hr.2.1
      rw [show 2 * t + (w.2.1 - 2 * t) = w.2.1 by omega] at this
      exact .of w1 (congrArg BitVec.toNat this.symm)
    · refine ⟨8, [], depth m0, h2, by omega, fun st1 hl1 _ _ _ _ ↦ ?_⟩
      have hc := hl1.2.1
      rw [h1] at hc
      have := not_eq (show (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (g.D - 1)) (BitVec.ofNat 64 (g.D + 1))) = true from hc.1)
      rw [ult64, ofNat_word (by omega), ofNat_word (by omega)] at this
      have := of_decide_eq_false this
      omega

end

omit [Host] in
theorem send_ws : ∀ e < 6, ((node e).ws.all fun w ↦ allWs.any fun x ↦ Nat.beq x.1 w.1 && (w.2 == .var (20 + x.2.2) && Nat.beq x.2.1 e && Nat.blt x.2.2 3)) = true := by decide +kernel

/-- **A node is sent.** -/
theorem send_node (H : Home') (hp : Placed productsCode k) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)])
    (hrc : RcAt m0.dmem) (hres : ReserveFull AllocAbort rt Sr) (hSr : Sr + 3184 ≤ S) {e : Nat} (he : e < 6) {x : BitVec 64} (P : Path' (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data)
    (h13 : reg h0 .r13 = BitVec.ofNat 64 (2 ^ 59)) (h592 : FW m0 h0 592 (off (reg m0 .rdx) 240).toNat) (h64 : FW m0 h0 64 (reg m0 .rdx).toNat) (W : NodesAt m0 nd allWs st.data.dmem) (G : Between6 nd x st.data)
    (hsrc : reg st.data (node e).src = reg m0 .rdx) (hlen : (g.ps.proof ++ bytes).length < 2 ^ 61) (hpc : st.pc = Host.addrOf (k + (node e).cnt)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' pv', st'.pc = Host.addrOf (k + (node e).next) → Path' (depth m0) (treesOf B g) l2 σ'' pv' (observed sp (nd e)) (bytes ++ (nd e).toBytes) st'.data → NodesAt m0 nd allWs st'.data.dmem → Between6 nd x st'.data →
      FrSame m0 [(672, 696)] st.data.dmem st'.data.dmem → reg st'.data (node e).out = reg m0 .rdx → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk : (node e).keep = [(.rbx, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 29), (.r13, c59), (.rbp, .var 23)] := by interval_cases e <;> rfl
  have hdir : (node e).dirty = [(672, 696)] := by interval_cases e <;> rfl
  have kr : ∀ (m : MachineData), RegsOk (sendV nd (reg h0 .rbp) x e) (node e).keep m ↔ Between6 nd x m ∧ reg m .r13 = BitVec.ofNat 64 (2 ^ 59) ∧ reg m .rbp = reg h0 .rbp := fun m ↦ by
    rw [hk]
    constructor
    · intro h
      exact ⟨⟨h _ (.head _), h _ (.tail _ (.tail _ (.head _))), h _ (.tail _ (.tail _ (.tail _ (.head _)))), h _ (.tail _ (.head _))⟩, h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), h _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h1, h4, h2, h3, h5, h6]
  refine site_step (p := node e) (v := sendV nd (reg h0 .rbp) x e) (x := nd e) H (psIn g m0) hp hD hDS Rc hrc hres hSr (node_ok e he) (limbsOf fun i hi ↦ by interval_cases e <;> interval_cases i <;> rfl) P.kept hpc hs P.tr hlen
    ⟨.of (P.frame.word rfl (by decide) h64) rfl, fun w hw ↦ ?_⟩ ((kr _).mpr ⟨G, P.r13.trans h13, P.rbp⟩) hsrc (fun _ ↦ .of (P.frame.word rfl (by decide) h592) rfl) (fun c st' h1 h2 h3 h4 ↦ stop st' (refused_sub (.head _) h1 h2 h3 h4))
    fun st2 σ2 pv2 h2 ↦ ?_
  · obtain ⟨⟨o, n, l⟩, hy, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp (send_ws e he) w hw)
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, Nat.blt_eq] at hc
    obtain ⟨c1, ⟨c2, c3⟩, c4⟩ := hc
    have := W _ hy
    rw [c1, c3] at this
    rw [c2]
    interval_cases l <;> exact this
  · obtain ⟨G2, r13, rbp⟩ := (kr _).mp h2.regs
    have hf := h2.since.frame
    rw [hdir] at hf
    refine cont st2 σ2 pv2 h2.pc ⟨h2.kept, rbp, r13.trans h13.symm, P.frame.into hf rfl, P.sub, P.own.trans (h2.since.blocks.sub P.sub), h2.transcript⟩ (W.keep hf (by decide +kernel)) G2 hf h2.out h2.reach

end

#guard_axioms pick
#guard_axioms load
#guard_axioms send_node

end ProverAsm.Bus.X64.Products.One
