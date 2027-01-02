module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Bus.X64.Products.Two.Model
public import ProverAsm.Bus.X64.Products.Two.Made
import all ProverAsm.Bus.X64.Products.Two.Made
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.Two.Cuts
import all ProverAsm.Bus.X64.Products.Two.Cuts
import all ProverAsm.Bus.X64.Products.Two.Model
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.FrameCopy
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.One.Nodes
import all ProverAsm.Bus.X64.Products.One.Nodes
import ProverAsm.Bus.X64.Products.Kit.Grow
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# A step of two levels: the three trees' first states, from 2039 to 2332

- `one_tree`: a tree's level goes into its state; the other trees and the states before are as they were.
- `levels`: the three trees one after another, and the copy of the three states to their place.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFew)
open ProverAsm.Bus.X64.Products.Roots
open ProverAsm.Bus.X64.Products.One (oneL)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- The ranges that the code for one tree writes. -/
def treeL (t : Nat) : List (Nat × Nat) := padL ++ madeL t

theorem treeL_ok : ∀ t < 3, within padL (treeL t) = true ∧ within (madeL t) (treeL t) = true ∧ clear padL (2664 + 24 * t) 8 = true ∧ clear padL (2656 + 24 * t) 8 = true ∧ clear (treeL t) 2624 72 = true ∧ clear (treeL t) 128 8 = true ∧
    clear (treeL t) 120 8 = true ∧ clear (madeL t) 2624 72 = true := by decide

/-- A new state keeps its words where the ranges `L` are off it. -/
theorem Made.keep {m0 m m' : MachineData} {o w : Nat} {V : Buf} {xs : List E} {L : List (Nat × Nat)} {own : List (BitVec 64 × Nat)} (h : Made m0 o w V xs m) (hf : FrSame m0 L m.dmem m'.dmem)
    (hc : ((List.range 13).all fun i ↦ clear L (o + 8 * i) 8 && Nat.ble (o + 8 * i + 8) 3072) = true) (ho : OwnSame own m.dmem m'.dmem) (hb : ∀ x ∈ V.block 24, x ∈ own) : Made m0 o w V xs m' :=
  ⟨fun i hi ↦ by
      have := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      exact hf.word this.1 this.2 (h.hdr i hi),
    Ag.es h.es (Buf.ag ho hb (by rw [List.length_append, List.length_replicate]; exact h.le)), h.le, h.small, h.ne, h.aligned⟩

/-- A tree that no level is taken of. -/
theorem treeAt_other {g : ProductsArgs} {m0 m : MachineData} {B : Bufs} {t u : Fin 3} {N o n : Nat} (hu : u ≠ t) (h : TreeAt g m0 B o n u m) : TreeAt g m0 (takeLevel B t N) o n u m :=
  ⟨h.outer, fun i hi ↦ by rw [level_take, ite_eq_right fun e ↦ hu e.1]; exact h.levels i hi⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {B : Bufs}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

/-- What the code for the tree `t` reads at its head, with the level `n - 2` to take. -/
structure AtH (g : ProductsArgs) (m0 : MachineData) (B : Bufs) (t : Fin 3) (n : Nat) (m : MachineData) : Prop where
  tree : TreeAt g m0 B (2624 + 24 * t.val) n t m
  rax : reg m .rax = (B.outer t).ptr
  r15 : reg m .r15 = BitVec.ofNat 64 (3 * (n - 2))
  r14 : t.val = 2 → reg m .r14 = BitVec.ofNat 64 n
  rdi : t.val ≠ 0 → reg m .rdi = BitVec.ofNat 64 (2 ^ (g.D - n))
  left : FW m0 m 128 n
  depth : FW m0 m 120 g.D

set_option maxHeartbeats 1000000 in
/-- **One tree's level goes into its state**, or the growth of its buffer is refused. -/
theorem one_tree (H : Home') (hp : Placed productsCode k) (Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])])) (hT : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])])
    (hres : ReserveStopFew AllocAbort (· < 2 ^ 57) coreReserveSym 24 8 rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Fin 3} {n q : Nat} (h2 : 2 ≤ n) (hnD : n ≤ g.D) (hD : g.D ≤ 56) (he : n % 2 = 0)
    (hsz : (g.P t).size = 2 ^ g.D) (P : Path' L hold h0 lines (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data) (hL : within (treeL t.val) L = true) (hh : ∀ b ∈ hold, b ∈ B.runBlocks g ∨ b ∈ l2)
    (A : AtH g m0 B t n st.data) (hq : t.val < 2 → FW m0 st.data (2664 + 24 * t.val) (g.D + 1) ∧ FW m0 st.data (2656 + 24 * t.val) q) (hpc : st.pc = Host.addrOf (k + (new t.val).h)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (V : Buf) (xs : List E) f, Path' L hold h0 lines f (treesOf (takeLevel B t (n - 2)) g) (V.block 24 ++ l2) σ'' pv sp bytes st'.data → StoresLevel xs ((layersOf g t).getD (n - 2) #[]) →
      Made m0 (672 + 104 * t.val) (2 ^ (g.D - n)) V xs st'.data → TreeAt g m0 (takeLevel B t (n - 2)) (2624 + 24 * t.val) (n - 2) t st'.data → (∀ u ≠ t, ∀ n', TreeAt g m0 B (2624 + 24 * u.val) n' u st.data → TreeAt g m0 (takeLevel B t (n - 2)) (2624 + 24 * u.val) n' u st'.data) →
      (∀ o w V' xs', Made m0 o w V' xs' st.data → (∀ x ∈ V'.block 24, x ∈ l2) → ((List.range 13).all fun i ↦ clear (treeL t.val) (o + 8 * i) 8 && Nat.ble (o + 8 * i + 8) 3072) = true → Made m0 o w V' xs' st'.data) →
      FrSame m0 (treeL t.val) st.data.dmem st'.data.dmem → (t.val = 0 → FW m0 st'.data 2288 (g.D - n)) → Reaches s0 st' →
      (t.val < 2 ∧ f = depth m0 ∧ st'.pc = Host.addrOf (k + (new (t.val + 1)).h) ∧ reg st'.data .rax = BitVec.ofNat 64 q ∧ reg st'.data .r15 = BitVec.ofNat 64 (3 * (n - 2)) ∧ reg st'.data .rdi = BitVec.ofNat 64 (2 ^ (g.D - n)) ∧
          (t.val = 1 → reg st'.data .r14 = BitVec.ofNat 64 n) ∨
        t.val = 2 ∧ f = depth m0 + 8 ∧ st'.pc = Kraken.label! "memcpy" ∧ retOf st'.data = Host.addrOf (k + 2332) ∧ reg st'.data .rdi = gf m0 1808 ∧ reg st'.data .rsi = gf m0 672 ∧ reg st'.data .rdx = BitVec.ofNat 64 312 ∧
          reg st'.data .r14 = BitVec.ofNat 64 n) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ht := t.isLt
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := treeL_ok t.val ht
  have c1 := A.tree.outer.le
  have bo : (B.outer t).block 24 = [((B.outer t).ptr, 24 * (B.outer t).cap)] := by rw [Buf.block, ite_eq_right (by omega)]
  have bt : ((B.outer t).ptr, 24 * (B.outer t).cap) ∈ (B.outer t).block 24 := bo ▸ List.mem_singleton_self _
  let O := (B.outer t).block 24
  let hold1 := (treesOf (takeLevel B t (n - 2)) g ++ l2).filter (· ∉ O)
  have sub1 : ∀ x ∈ treesOf (takeLevel B t (n - 2)) g, x ∈ treesOf B g := fun x hx ↦ (treesOf_take (B := B) (g := g) (t := t) (N := n - 2) (by omega)).mem_iff.mpr (List.mem_append_right _ hx)
  have nd := own_nodup P.kept
  have nd1 : (treesOf B g).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have nd2 : ∀ x ∈ treesOf B g, x ∉ l2 := fun x hx hx' ↦ (List.nodup_append.mp nd).2.2 x (List.mem_append_left _ hx) x hx' rfl
  have oT : ∀ x ∈ O, x ∈ B.treeBlocks g t := fun x hx ↦ List.mem_append_left _ hx
  have oB : ∀ x ∈ O, x ∈ treesOf B g := fun x hx ↦ tree_mem t x (oT x hx)
  have nl : ∀ x ∈ l2, x ∈ hold1 := fun x hx ↦ List.mem_filter.mpr ⟨List.mem_append_right _ hx, decide_eq_true fun h ↦ nd2 x (oB x h) hx⟩
  have nr : ∀ x ∈ B.runBlocks g, x ∈ hold1 := fun x hx ↦ List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hx), decide_eq_true fun h ↦
    (List.nodup_append.mp nd1).2.2 x hx x (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, oT x h⟩) rfl⟩
  have nu : ∀ u ≠ t, ∀ x ∈ B.treeBlocks g u, x ∈ hold1 := fun u hu x hx ↦ List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, by rw [treeBlocks_other hu]; exact hx⟩)),
    decide_eq_true fun h ↦ (trees_nodup (g := g) (by rw [← List.append_assoc]; exact nd)).2 u t hu x hx (oT x h)⟩
  have hh1 : ∀ b ∈ hold, b ∈ hold1 := fun b hb ↦ (hh b hb).elim (nr b) (nl b)
  have P0 : Path' (treeL t.val) hold1 st.data lines (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data := Path.start P.kept P.tr fun b hb ↦ (List.mem_append.mp (List.mem_of_mem_filter hb)).elim (fun h ↦ List.mem_append_left _ (sub1 b h)) (List.mem_append_right _)
  refine take H hp Ro hT hres hSr hop (t := t) (N := n - 2) (n := n) (by omega) hnD hD (by omega) hsz P0 a1 (fun b hb ↦ List.mem_of_mem_filter hb) (fun x hx h ↦ of_decide_eq_true (List.mem_filter.mp h).2 hx) A.tree A.rax A.r15 A.r14 A.left hpc hs stop
    fun st1 σ1 V xs hpc1 P1 y E1 v1 v2 v3 v4 w1 w2 rr T1 f1 lv hs1 ↦ ?_
  have treeF : ∀ {m m' : MachineData}, FrSame m0 (treeL t.val) m.dmem m'.dmem → ∀ u : Fin 3, Ag m.dmem m'.dmem (gf m0 (2624 + 24 * u.val)) 24 := fun {m m'} hf u ↦ by
    have a := (hf.ag (o := 2624) (n := 72) a5 (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    rwa [off, ← gf_add] at a
  refine state H hp P1 ht a2 (q := q) (V := V) h2 hnD hD (len := xs.length + pad xs.length) (by omega) ⟨w1, w2, rr, f1.word (by decide) (by decide) A.left, f1.word (by decide) (by decide) A.depth, fun h ↦ ⟨?_, f1.word a3 (by omega) (hq h).1, f1.word a4 (by omega) (hq h).2⟩, fun h ↦ ?_, fun h ↦ ?_⟩ hpc1 hs1
    (fun h st2 hpc2 P2 f2 q2 hdr h1 h2' h3 h4 h5 hs2 ↦ ?_) (fun h st2 hpc2 hr P2 f2 q2 hdr h1 h2' h3 h4 hs2 ↦ ?_)
  · refine (lv (.r15, .reg .r15) ?_).trans A.r15
    interval_cases h6 : t.val
    exacts [.head _, .head _]
  · refine (lv (.rdi, .reg .rdi) ?_).trans (A.rdi h)
    interval_cases h6 : t.val
    exacts [absurd rfl h, .tail _ (.head _), .tail _ (.head _)]
  · refine (lv (.r14, .reg .r14) ?_).trans (A.r14 h)
    rw [h]; exact .head _
  all_goals
    have T2 : TreeAt g m0 (takeLevel B t (n - 2)) (2624 + 24 * t.val) (n - 2) t st2.data := by
      have a := (f2.ag (o := 2624) (n := 72) a8 (by decide)).part (o := 24 * t.val) (k := 24) (by omega)
      rw [off, ← gf_add] at a
      exact T1.keep (own := treesOf (takeLevel B t (n - 2)) g) a (fun b hb q' hq' ↦ q2 q' (P1.kept.own_stk H (List.mem_append_left _ (List.mem_append_left _ hb)) hq')) fun x hx ↦ tree_mem t x hx
    have U2 : ∀ u ≠ t, ∀ n', TreeAt g m0 B (2624 + 24 * u.val) n' u st.data → TreeAt g m0 (takeLevel B t (n - 2)) (2624 + 24 * u.val) n' u st2.data := fun u hut n' hu ↦ treeAt_other hut (hu.keep (treeF P2.frame u) P2.own (nu u hut))
    have M2 : Made m0 (672 + 104 * t.val) (2 ^ (g.D - n)) V xs st2.data := ⟨hdr, Ag.es E1 (Buf.ag (own := V.block 24) (fun b hb q' hq' ↦ q2 q' (P1.kept.own_stk H (List.mem_append_right _ (List.mem_append_left _ hb)) hq')) (fun _ h ↦ h)
      (by rw [List.length_append, List.length_replicate]; exact v1)), v1, v2, v3, v4⟩
    have K2 : ∀ o w V' xs', Made m0 o w V' xs' st.data → (∀ x ∈ V'.block 24, x ∈ l2) → ((List.range 13).all fun i ↦ clear (treeL t.val) (o + 8 * i) 8 && Nat.ble (o + 8 * i + 8) 3072) = true → Made m0 o w V' xs' st2.data :=
      fun o w V' xs' h6 h7 h8 ↦ h6.keep P2.frame h8 P2.own fun x hx ↦ nl x (h7 x hx)
  · exact cont st2 σ1 V xs _ (Path.join P P2 hh1 hL) y M2 T2 U2 K2 P2.frame h5 hs2 (.inl ⟨h, rfl, hpc2, h1, h2', h3, h4⟩)
  · exact cont st2 σ1 V xs _ (Path.join P P2 hh1 hL) y M2 T2 U2 K2 P2.frame (fun h0 ↦ by omega) hs2 (.inr ⟨h, rfl, hpc2, hr, h1, h2', h3, h4⟩)

/-- The ranges that the code from 2039 to 2332 writes. -/
def levelsL : List (Nat × Nat) := [(128, 136), (488, 512), (2584, 2592), (1472, 1496), (160, 168), (224, 232), (1216, 1240), (672, 984), (2288, 2296), (1808, 2120)]

omit [Host] in
theorem levelsL_ok : within [(128, 136), (488, 512), (2584, 2592)] levelsL = true ∧ (∀ t < 3, within (treeL t) levelsL = true ∧ clear (treeL t) 488 24 = true ∧ clear (treeL t) 2584 8 = true) ∧ within [(1808, 1808 + 312)] levelsL = true ∧
    clear (treeL 1) 2288 8 = true ∧ clear (treeL 2) 2288 8 = true ∧ clear [(1808, 1808 + 312)] 2624 72 = true := by decide

omit [Host] in
theorem made_clear : ∀ t < 3, ∀ u < 3, u ≠ t → ((List.range 13).all fun i ↦ clear (treeL t) (672 + 104 * u + 8 * i) 8 && Nat.ble (672 + 104 * u + 8 * i + 8) 3072) = true := by decide

omit [Host] in
/-- The word of an address from a `usize`. -/
theorem fw_usize {m0 m : MachineData} {o i v : Nat} (h : UsizeAt m.dmem (off (gf m0 o) i) v) : FW m0 m (o + i) v := by
  unfold FW
  rw [gf_add]
  exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h

omit [Host] in
theorem fw_at {m0 m : MachineData} {a b v : Nat} (h : FW m0 m a v) (e : a = b) : FW m0 m b v := e ▸ h

/-- The buffers after the level `N` of each tree was taken. -/
def takeAll (B : Bufs) (N : Nat) : Bufs := takeLevel (takeLevel (takeLevel B 0 N) 1 N) 2 N

set_option maxHeartbeats 1000000 in
/-- **The three trees' states are made**: each has the scalars of its level `n - 2`, filled with ones to a multiple of four, and no run of ones yet. -/
theorem levels (H : Home') (hp : Placed productsCode k) (Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])])) (hT : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])])
    (hres : ReserveStopFew AllocAbort (· < 2 ^ 57) coreReserveSym 24 8 rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {n a b c : Nat} (h2 : 2 ≤ n) (hnD : n ≤ g.D) (hD : g.D ≤ 56) (he : n % 2 = 0)
    (hsz : ∀ t, (g.P t).size = 2 ^ g.D) (P : Path' L hold h0 lines (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data) (hL : within levelsL L = true) (hh : ∀ b ∈ hold, b ∈ B.runBlocks g ∨ b ∈ l2)
    (trees : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) n u st.data) (hdep : FW m0 st.data 120 g.D) (hb : reg st.data .rbx = BitVec.ofNat 64 b) (hb' : b < 2 ^ 64) (h14 : reg st.data .r14 = BitVec.ofNat 64 n) (h80 : FW m0 st.data 80 c)
    (h32 : FW m0 st.data 32 a) (hpc : st.pc = Host.addrOf (k + 2039)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (V : Fin 3 → Buf) (xs : Fin 3 → List E), st'.pc = Host.addrOf (k + 2332) → Path' L hold h0 lines (depth m0) (treesOf (takeAll B (n - 2)) g) ((V 2).block 24 ++ ((V 1).block 24 ++ ((V 0).block 24 ++ l2))) σ'' pv sp bytes st'.data →
      (∀ t, StoresLevel (xs t) ((layersOf g t).getD (n - 2) #[])) → (∀ t : Fin 3, Made m0 (1808 + 104 * t.val) (2 ^ (g.D - n)) (V t) (xs t) st'.data) → (∀ u : Fin 3, TreeAt g m0 (takeAll B (n - 2)) (2624 + 24 * u.val) (n - 2) u st'.data) →
      reg st'.data .r14 = BitVec.ofNat 64 n → FW m0 st'.data 488 c → FW m0 st'.data 496 a → FW m0 st'.data 504 b → FW m0 st'.data 2584 (n - 2) → FW m0 st'.data 2288 (g.D - n) → FW m0 st'.data 128 n → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨lS, lT, lM, l21, l22, lc⟩ := levelsL_ok
  have tr : ∀ {m : MachineData} {B' : Bufs} {u : Fin 3} {n' : Nat}, TreeAt g m0 B' (2624 + 24 * u.val) n' u m → FW m0 m (2624 + 24 * u.val + 16) (g.D + 1) ∧ FW m0 m (2624 + 24 * u.val + 8) (B'.outer u).ptr.toNat := fun h ↦ ⟨fw_usize h.outer.len, fw_usize h.outer.ptr⟩
  have runs : ∀ t, ∀ b ∈ B.runBlocks g, b ∈ (takeLevel B t (n - 2)).runBlocks g := fun _ _ h ↦ h
  refine start H hp P (within_trans lS hL) h2 hnD hD hb hb' h14 h80 h32 (fw_at (tr (trees 0)).1 rfl) (fw_at (tr (trees 0)).2 rfl) hpc hs fun st1 hpc1 P1 f1 q1 r1 r2 w128 w488 w496 w504 w2584 hs1 ↦ ?_
  have t1 : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) n u st1.data := fun u ↦ by
    have a := (f1.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    rw [off, ← gf_add] at a
    exact (trees u).keep (own := treesOf B g) a (fun b hb q' hq' ↦ q1 q' (P.kept.own_stk H (List.mem_append_left _ (List.mem_append_left _ hb)) hq')) fun x hx ↦ tree_mem u x hx
  have d1 := f1.word (o := 120) (by decide) (by decide) hdep
  refine one_tree H hp Ro hT hres hSr hop (t := 0) (q := (B.outer 1).ptr.toNat) h2 hnD hD he (hsz 0) P1 (within_trans (lT 0 (by decide)).1 hL) hh ⟨t1 0, r1.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), r2, fun h ↦ absurd h (by decide), fun h ↦ absurd rfl h, w128, d1⟩
    (fun _ ↦ ⟨fw_at (tr (t1 1)).1 rfl, fw_at (tr (t1 1)).2 rfl⟩) hpc1 hs1 stop fun st2 σ2 V0 xs0 f P2 y0 M0 t20 u2 k2 f2 w2288 hs2 hplace ↦ ?_
  obtain ⟨-, rfl, hpc2, e1, e2, e3, -⟩ := hplace.resolve_right fun h ↦ absurd h.1 (by decide)
  have t21 := u2 1 (by decide) n (t1 1)
  have t22 := u2 2 (by decide) n (t1 2)
  refine one_tree H hp Ro hT hres hSr hop (t := 1) (q := (B.outer 2).ptr.toNat) h2 hnD hD he (hsz 1) P2 (within_trans (lT 1 (by decide)).1 hL) (fun b hb ↦ (hh b hb).imp (runs 0 b) (List.mem_append_right _))
    ⟨t21, e1.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl), e2, fun h ↦ absurd h (by decide), fun _ ↦ e3, f2.word (by decide) (by decide) w128, f2.word (by decide) (by decide) d1⟩
    (fun _ ↦ ⟨fw_at (tr t22).1 rfl, fw_at (tr t22).2 rfl⟩) hpc2 hs2 stop fun st3 σ3 V1 xs1 f P3 y1 M1 t31 u3 k3 f3 _ hs3 hplace ↦ ?_
  obtain ⟨-, rfl, hpc3, e1', e2', e3', e4'⟩ := hplace.resolve_right fun h ↦ absurd h.1 (by decide)
  have t30 := u3 0 (by decide) _ t20
  have t32 := u3 2 (by decide) n t22
  refine one_tree H hp Ro hT hres hSr hop (t := 2) (q := 0) h2 hnD hD he (hsz 2) P3 (within_trans (lT 2 (by decide)).1 hL) (fun b hb ↦ (hh b hb).imp (fun h ↦ runs 1 b (runs 0 b h)) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h))
    ⟨t32, e1'.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl), e2', fun _ ↦ e4' rfl, fun _ ↦ e3', f3.word (by decide) (by decide) (f2.word (by decide) (by decide) w128), f3.word (by decide) (by decide) (f2.word (by decide) (by decide) d1)⟩
    (fun h ↦ absurd h (by decide)) hpc3 hs3 stop fun st4 σ4 V2 xs2 f P4 y2 M2 t42 u4 k4 f4 _ hs4 hplace ↦ ?_
  obtain ⟨-, rfl, hpc4, hr, hdi, hsi, hdx, h14'⟩ := hplace.resolve_left fun h ↦ absurd h.1 (by decide)
  have N0 := k4 _ _ _ _ (k3 _ _ _ _ M0 (fun x hx ↦ List.mem_append_left _ hx) (made_clear 1 (by decide) 0 (by decide) (by decide))) (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) (made_clear 2 (by decide) 0 (by decide) (by decide))
  have N1 := k4 _ _ _ _ M1 (fun x hx ↦ List.mem_append_left _ hx) (made_clear 2 (by decide) 1 (by decide) (by decide))
  refine frame_copy H hcpy hSr P4.kept (o := 672) (o' := 1808) (n := 312) (by decide) (by decide) (by decide) (.inl (by decide)) hpc4 hdi hsi (by rw [hdx]; rfl) hs4 fun st5 hk5 ha5 cp ↦ ?_
  have P5 := P4.after (L := L) (hold' := hold) hk5 ha5 (within_trans lM hL) (fun _ h ↦ h) (fun b hb ↦ P4.mem hb) P4.sub (tr_after H (psIn g m0) hop P4.tr hk5 ha5 fun b hb ↦ ⟨List.mem_append_left _ (List.mem_append_right _ hb), List.mem_append_left _ (List.mem_append_right _ hb)⟩)
  have all4 : ∀ x, x ∈ (V2.block 24 ++ (V1.block 24 ++ (V0.block 24 ++ l2))) → x ∈ treesOf (takeAll B (n - 2)) g ++ pv.block 1 ++ (V2.block 24 ++ (V1.block 24 ++ (V0.block 24 ++ l2))) := fun x hx ↦ List.mem_append_right _ hx
  have mv : ∀ {t : Nat} {V : Buf} {xs : List E}, t < 3 → (∀ x ∈ V.block 24, x ∈ V2.block 24 ++ (V1.block 24 ++ (V0.block 24 ++ l2))) → Made m0 (672 + 104 * t) (2 ^ (g.D - n)) V xs st4.data → Made m0 (1808 + 104 * t) (2 ^ (g.D - n)) V xs st5.data := fun {t V xs} ht hV M ↦
    ⟨fun i hi ↦ word_moved (M.hdr i hi) fun j hj ↦ by
        have := cp (104 * t + 8 * i + j) (by omega)
        rwa [← gf_add, ← gf_add, show 1808 + (104 * t + 8 * i + j) = 1808 + 104 * t + 8 * i + j by omega, show 672 + (104 * t + 8 * i + j) = 672 + 104 * t + 8 * i + j by omega, gf_add, gf_add m0 (672 + 104 * t + 8 * i)] at this,
      Ag.es M.es (Buf.ag ha5.blocks (fun x hx ↦ all4 x (hV x hx)) (by rw [List.length_append, List.length_replicate]; exact M.le)), M.le, M.small, M.ne, M.aligned⟩
  have tk : ∀ (u : Fin 3), TreeAt g m0 (takeAll B (n - 2)) (2624 + 24 * u.val) (n - 2) u st4.data → TreeAt g m0 (takeAll B (n - 2)) (2624 + 24 * u.val) (n - 2) u st5.data := fun u h ↦ by
    have a := (ha5.frame.ag (o := 2624) (n := 72) lc (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    rw [off, ← gf_add] at a
    exact h.keep a ha5.blocks fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ (tree_mem u x hx))
  have w : ∀ {o v : Nat}, clear (treeL 0) o 8 = true → clear (treeL 1) o 8 = true → clear (treeL 2) o 8 = true → clear [(1808, 1808 + 312)] o 8 = true → o + 8 ≤ 3072 → FW m0 st1.data o v → FW m0 st5.data o v := fun c1 c2 c3 c4 ho h ↦
    ha5.frame.word c4 ho (f4.word c3 ho (f3.word c2 ho (f2.word c1 ho h)))
  exact cont st5 σ4 ![V0, V1, V2] ![xs0, xs1, xs2] (ha5.pc.trans hr) P5 (by intro t; match t with | 0 => exact y0 | 1 => exact y1 | 2 => exact y2)
    (by
      intro t
      match t with
      | 0 => exact mv (by decide) (fun x hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))) N0
      | 1 => exact mv (by decide) (fun x hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)) N1
      | 2 => exact mv (by decide) (fun x hx ↦ List.mem_append_left _ hx) M2)
    (by intro u; match u with | 0 => exact tk 0 (u4 0 (by decide) _ t30) | 1 => exact tk 1 (u4 1 (by decide) _ t31) | 2 => exact tk 2 t42)
    ((ha5.regs .r14 rfl).trans h14') (w (by decide) (by decide) (by decide) (by decide) (by decide) w488) (w (by decide) (by decide) (by decide) (by decide) (by decide) w496) (w (by decide) (by decide) (by decide) (by decide) (by decide) w504)
    (w (by decide) (by decide) (by decide) (by decide) (by decide) w2584) (ha5.frame.word (by decide) (by decide) (f4.word (by decide) (by decide) (f3.word (by decide) (by decide) (w2288 rfl)))) (w (by decide) (by decide) (by decide) (by decide) (by decide) w128) ha5.reach

end

#guard_axioms one_tree
#guard_axioms levels

end ProverAsm.Bus.X64.Products.Two
