module

public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.Grow
import ProverAsm.Bus.X64.Products.Two.Cuts
import all ProverAsm.Bus.X64.Products.Two.Cuts
import ProverAsm.Bus.X64.Products.Two.Walks
import ProverAsm.Bus.X64.Products.Two.Model
import all ProverAsm.Bus.X64.Products.Two.Model
import ProverAsm.Bus.X64.Products.One.Nodes
import all ProverAsm.Bus.X64.Products.One.Nodes
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import all ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Model.Gkr.Products.Build
import ProverAsm.Model.Gkr.Products.Levels
import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A step of two levels: a level is taken and padded (2053 to 2121, and its two copies)

- `header`: the trees' `Vec`s after the level's header was replaced by an empty one.
- `take`: from the head of one tree's code to its `Vec` of padded scalars. Its one other end is a refused growth.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFew)
open ProverAsm.Bus.X64.Products.Roots
open ProverAsm.Bus.X64.Products.One (oneL)
open ProverAsm.Bus.X64.Products.Begin (add64 mul64 ofNat_word sub_ofNat eq64 ult64)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState}
  {lines : Nat → BitVec 64 × Nat} {R : MachineState → Prop} {own l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)} {B : Bufs}

local notation "Path'" => Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

omit [Host] in
/-- One stretch after another. -/
theorem join [Host] {L2 hold2 a1 a2 : List _} {f f' : Nat} {σ1 : RtState} {pv1 : VecHdr} {sp1 : Sponge} {bytes1 : List UInt8} {m1 m2 : MachineData} (P1 : Path' L hold h0 lines f a1 a2 σ1 pv1 sp1 bytes1 m1)
    (P2 : Path' L2 hold2 m1 lines f' l1 l2 σ' pv sp bytes m2) (hh : ∀ b ∈ hold, b ∈ hold2) (hL : within L2 L = true) : Path' L hold h0 lines f' l1 l2 σ' pv sp bytes m2 :=
  ⟨P2.kept, P2.rbp.trans P1.rbp, P2.r13.trans P1.r13, P1.frame.into P2.frame hL, fun b hb ↦ P2.sub b (hh b hb), P1.own.trans (P2.own.sub hh), P2.tr⟩

/-- **The header of the level `N` is an empty `Vec`'s.** -/
theorem header (H : Home') {m m1 : MachineData} {t : Fin 3} {N n : Nat} (hN : N < n) (hND : N ≤ g.D) (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ' lines own m) (ho : ∀ x ∈ B.treeBlocks g t, x ∈ own)
    (hnd : (B.treeBlocks g t).Nodup) (tree : TreeAt g m0 B (2624 + 24 * t.val) n t m) (hf : FrSame m0 padL m.dmem m1.dmem)
    (same : ∀ q, ¬ scratchRet m0 S q → ¬ InRange ((B.outer t).ptr + BitVec.ofNat 64 (24 * N)) 24 q → m1.dmem.get? q = m.dmem.get? q)
    (w0 : WordAt m1.dmem ((B.outer t).ptr + BitVec.ofNat 64 (24 * N)) 8 0) (w1 : WordAt m1.dmem ((B.outer t).ptr + BitVec.ofNat 64 (24 * N) + BitVec.ofNat 64 8) 8 8)
    (w2 : WordAt m1.dmem ((B.outer t).ptr + BitVec.ofNat 64 (24 * N) + BitVec.ofNat 64 16) 8 0) :
    TreeAt g m0 (takeLevel B t N) (2624 + 24 * t.val) N t m1 ∧ ∀ i ≤ g.D, ∀ xs : List E, xs.length ≤ (B.level t i).cap → EsAt m.dmem (B.level t i).ptr xs → EsAt m1.dmem (B.level t i).ptr xs := by
  have c1 := tree.outer.le
  have b1 : ((B.outer t).ptr, 24 * (B.outer t).cap) ∈ (B.outer t).block 24 := by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self
  have lo := own_live hk (ho _ (List.mem_append_left _ b1))
  have hc : ((B.outer t).ptr + BitVec.ofNat 64 (24 * N)).toNat = (B.outer t).ptr.toNat + 24 * N := toNat_add_ofNat _ _ (by have := lo.2.2.2.2.2; simp only at this; omega)
  have nc : NoWrap ((B.outer t).ptr + BitVec.ofNat 64 (24 * N)) 24 := by unfold NoWrap; have := lo.2.2.2.2.2; simp only at this; omega
  have buf : ∀ i ≤ g.D, ∀ xs : List E, xs.length ≤ (B.level t i).cap → EsAt m.dmem (B.level t i).ptr xs → EsAt m1.dmem (B.level t i).ptr xs := fun i hi xs hx he ↦ Ag.es he fun u hu ↦ by
    have b2 : ((B.level t i).ptr, 24 * (B.level t i).cap) ∈ (List.range (g.D + 1)).flatMap fun i ↦ (B.level t i).block 24 := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), by
      rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self⟩
    have hu' : InRange (B.level t i).ptr (24 * (B.level t i).cap) ((B.level t i).ptr + BitVec.ofNat 64 u) := inRange_lt' (by omega)
    refine same _ (hk.own_stk H (ho _ (List.mem_append_right _ b2)) hu') fun hx' ↦ ?_
    have h5 : InRange (B.outer t).ptr (24 * (B.outer t).cap) ((B.level t i).ptr + BitVec.ofNat 64 u) := by
      have := (inRange_iff nc).mp hx'
      exact (inRange_iff lo.2.1).mpr (by simp only at this ⊢; omega)
    exact (List.nodup_append.mp hnd).2.2 _ b1 _ b2 (own_eq hk (ho _ (List.mem_append_left _ b1)) (ho _ (List.mem_append_right _ b2)) h5 hu')
  have a := (hf.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * t.val) (k := 24) (by omega)
  rw [off, ← gf_add] at a
  refine ⟨⟨tree.outer.keep a, fun i hi ↦ ?_⟩, buf⟩
  by_cases hi' : i = N
  · subst hi'
    rw [level_take, ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨[], ⟨ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (by decide), ProverAsm.Bus.X64.usizeAt_of_wordAt w1 (by decide), ProverAsm.Bus.X64.usizeAt_of_wordAt w2 (by decide), le_rfl, by decide, by decide, by decide⟩, ⟨by show (8 : BitVec 64).toNat + 0 ≤ _; decide, fun u hu ↦ absurd hu (Nat.not_lt_zero _)⟩, fun h ↦ absurd h (Nat.lt_irrefl _)⟩
  · rw [level_take, ite_eq_right fun e ↦ hi' e.2]
    obtain ⟨xs, x1, x2, x3⟩ := tree.levels i hi
    refine ⟨xs, x1.keep fun u hu ↦ ?_, buf i hi xs x1.le x2, fun h ↦ x3 (by omega)⟩
    have e : off (B.outer t).ptr (24 * i) + BitVec.ofNat 64 u = (B.outer t).ptr + BitVec.ofNat 64 (24 * i + u) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    refine same _ (hk.own_stk H (ho _ (List.mem_append_left _ b1)) (inRange_lt' (by simp only; omega))) fun hx' ↦ ?_
    have h5 := (inRange_iff nc).mp hx'
    have h6 : ((B.outer t).ptr + BitVec.ofNat 64 (24 * i + u)).toNat = (B.outer t).ptr.toNat + (24 * i + u) := toNat_add_ofNat _ _ (by have := lo.2.2.2.2.2; simp only at this; omega)
    omega

omit [Host] in
/-- Where the registers that stay are in the wants of `atH`. -/
theorem live_mem : ∀ t < 3, ∀ p ∈ live t, p.2 = .reg p.1 ∧ (p.1 = .r15 ∧ (Reg64.r15, Sym.var 21) ∈ liveH t ∧ t < 2 ∨ p ∈ liveH t ∧ (p.1 = .r14 ∧ t = 2 ∨ p.1 = .rdi ∧ t ≠ 0)) := fun t ht p hp ↦ by
  interval_cases t <;> simp only [live, List.mem_cons, List.not_mem_nil, or_false] at hp
  · subst hp; exact ⟨rfl, .inl ⟨rfl, .head _, by decide⟩⟩
  · rcases hp with rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, .head _, by decide⟩⟩, ⟨rfl, .inr ⟨.tail _ (.head _), .inr ⟨rfl, by decide⟩⟩⟩]
  · rcases hp with rfl | rfl
    exacts [⟨rfl, .inr ⟨.head _, .inl ⟨rfl, rfl⟩⟩⟩, ⟨rfl, .inr ⟨.tail _ (.head _), .inr ⟨rfl, by decide⟩⟩⟩]

omit [Host] in
theorem new_saved : ∀ t < 3, calleeSaved (new t).rR = true ∧ calleeSaved (new t).rX = true := by decide

omit [Host] in
theorem eq_dec (x y : BitVec 64) : CmpOp.eq.apply .W64 x y = decide (x = y) := eq64 rfl

omit [Host] in
/-- A word that is a small number. -/
theorem word_nat {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : WordAt d a 8 (BitVec.ofNat 64 n).toNat) : WordAt d a 8 n := by rwa [ofNat_word hn] at h

/-- The tests of `atH` in numbers. -/
theorem tests {env : Env} {n c : Nat} (h0 : 0 < n) (hn : n < 2 ^ 58) (hc : n ≤ c) (hc' : c < 2 ^ 63) (h24 : env.vars 24 = BitVec.ofNat 64 n) (h22 : env.vars 22 = BitVec.ofNat 64 c) :
    missS.eval env = BitVec.ofNat 64 (pad n) ∧ noneC.eval env = decide (pad n = 0) ∧ growC.eval env = decide (c - n < pad n) := by
  have hr := round_eval h0 hn h24
  have hp := pad_le h0
  have e1 : missS.eval env = BitVec.ofNat 64 (pad n) := by
    show BinOp.sub.apply .W64 (roundS.eval env) (env.vars 24) = _
    rw [hr, h24, sub_ofNat (by omega), Nat.add_sub_cancel_left]
  have e2 : roomS.eval env = BitVec.ofNat 64 (c - n) := by
    show BinOp.sub.apply .W64 (env.vars 22) (env.vars 24) = _
    rw [h22, h24, sub_ofNat hc]
  refine ⟨e1, ?_, ?_⟩
  · show (CmpOp.ult.apply .W64 (roundS.eval env) (env.vars 24) || CmpOp.eq.apply .W64 (roundS.eval env) (env.vars 24)) = _
    rw [hr, h24, ult64, eq_dec, ← Bool.decide_or, decide_eq_decide, ← BitVec.toNat_inj, ofNat_word (by omega), ofNat_word (by omega)]
    omega
  · show (!CmpOp.ult.apply .W64 (missS.eval env) (roomS.eval env) && !CmpOp.eq.apply .W64 (missS.eval env) (roomS.eval env)) = _
    rw [e1, e2, ult64, eq_dec, ← decide_not, ← decide_not, ← Bool.decide_and, decide_eq_decide, ← BitVec.toNat_inj, ofNat_word (by omega), ofNat_word (by omega)]
    omega

set_option maxHeartbeats 1000000 in
/-- **One tree's level is taken and padded with ones**, or the growth of its buffer is refused. -/
theorem take (H : Home') (hp : Placed productsCode k) (Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])])) (hT : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])])
    (hres : ReserveStopFew AllocAbort (· < 2 ^ 57) coreReserveSym 24 8 rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) {t : Fin 3} {N n : Nat} (hN : N < n) (hnD : n ≤ g.D) (hD : g.D ≤ 56) (he : N % 2 = 0)
    (hsz : (g.P t).size = 2 ^ g.D) (P : Path' L hold h0 lines (depth m0) (treesOf B g) l2 σ' pv sp bytes st.data) (hL : within padL L = true) (hh : ∀ b ∈ hold, b ∈ treesOf (takeLevel B t N) g ++ l2)
    (ho : ∀ x ∈ (B.outer t).block 24, x ∉ hold) (tree : TreeAt g m0 B (2624 + 24 * t.val) n t st.data) (hax : reg st.data .rax = (B.outer t).ptr) (h15 : reg st.data .r15 = BitVec.ofNat 64 (3 * N))
    (h14 : t.val = 2 → reg st.data .r14 = BitVec.ofNat 64 n) (h128 : FW m0 st.data 128 n) (hpc : st.pc = Host.addrOf (k + (new t.val).h)) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' (V : Buf) (xs : List E), st'.pc = Host.addrOf (k + (new t.val).j) → Path' L hold h0 lines (depth m0) (treesOf (takeLevel B t N) g) (V.block 24 ++ l2) σ'' pv sp bytes st'.data → StoresLevel xs ((layersOf g t).getD N #[]) →
      EsAt st'.data.dmem V.ptr (xs ++ List.replicate (pad xs.length) 1) → xs.length + pad xs.length ≤ V.cap → V.cap < 2 ^ 59 → V.ptr ≠ 0 → V.ptr.toNat % 8 = 0 → FW m0 st'.data 1472 V.cap → FW m0 st'.data 1480 V.ptr.toNat →
      reg st'.data (new t.val).rR = BitVec.ofNat 64 (xs.length + pad xs.length) → TreeAt g m0 (takeLevel B t N) (2624 + 24 * t.val) N t st'.data → FrSame m0 padL st.data.dmem st'.data.dmem →
      (∀ p ∈ live t.val, reg st'.data p.1 = reg st.data p.1) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨xs, x1, x2, x3⟩ := tree.levels N (by omega)
  have y := x3 hN (.inl he)
  have l0 : 0 < xs.length := y.1
  have l1 : xs.length ≤ 2 ^ 56 := by
    refine y.2.1.trans ?_
    rw [layersOf, ProverAsm.Model.Gkr.getD_treeLayers _ _ _ (by omega), ProverAsm.Model.Gkr.size_treeLevel_pow hsz (by omega)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpad := pad_le l0
  have hlc := x1.le
  have c1 := tree.outer.le
  have ht := t.isLt
  let V0 := B.level t N
  let c : BitVec 64 := (B.outer t).ptr + BitVec.ofNat 64 (24 * N)
  have bo : ((B.outer t).ptr, 24 * (B.outer t).cap) ∈ (B.outer t).block 24 := by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_cons_self
  have bt : ((B.outer t).ptr, 24 * (B.outer t).cap) ∈ treesOf B g := tree_mem t _ (List.mem_append_left _ bo)
  have bv : V0.block 24 = [(V0.ptr, 24 * V0.cap)] := by rw [Buf.block, ite_eq_right (show V0.cap ≠ 0 by show (B.level t N).cap ≠ 0; omega)]
  have mid : ∀ x ∈ treesOf B g, x ∈ treesOf B g ++ pv.block 1 ++ l2 := fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)
  have hperm : (V0.block 24 ++ (treesOf (takeLevel B t N) g ++ pv.block 1 ++ l2)).Perm (treesOf B g ++ pv.block 1 ++ l2) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact (((treesOf_take (by omega)).symm.append_right _).append_right _)
  have hperm2 : ∀ V : Buf, (treesOf (takeLevel B t N) g ++ pv.block 1 ++ (V.block 24 ++ l2)).Perm (V.block 24 ++ (treesOf (takeLevel B t N) g ++ pv.block 1 ++ l2)) := fun V ↦ by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have lo := own_live P.kept (mid _ bt)
  have l2v := own_live P.kept (hperm.subset (List.mem_append_left _ (bv ▸ List.mem_singleton_self _)))
  have cs : Seen S m0 st.data.dmem (c, 24) := (own_seen H P.kept (mid _ bt)).part (by simp only; omega) (by decide)
  have hc : c.toNat = (B.outer t).ptr.toNat + 24 * N := toNat_add_ofNat _ _ (by have := lo.2.2.2.2.2; simp only at this; omega)
  let vs : List (BitVec 64) := [c, 0, (B.outer t).ptr, BitVec.ofNat 64 (3 * N), BitVec.ofNat 64 V0.cap, V0.ptr, BitVec.ofNat 64 xs.length]
  have hrs : (atH t.val).regions (ghosts m0 vs) = frameReg m0 :: [(c, 24)] := rfl
  have b1 : ((atH t.val).envAt k (ghosts m0 vs) st.data).base 1 = c := base_at (i := 0) hrs rfl
  obtain ⟨e1, e2, e3⟩ := tests (env := (atH t.val).envAt k (ghosts m0 vs) st.data) l0 (by omega) hlc x1.small rfl rfl
  have hst := (stays_ok t.val ht).1
  have hV0 : V0.cap < 2 ^ 59 := by have := l2v.2.2.2.1; simp only at this; omega
  -- after the header was written
  have key : ∀ {st1 : MachineState} {w : Want}, w.wrR = [(1, 0, 24)] → w.wordsR = [(1, 0, .lit 0), (1, 8, .lit 8), (1, 16, .lit 0)] → w.dead = false → within w.wr padL = true →
      Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines (treesOf B g ++ pv.block 1 ++ l2) (atH t.val) (ghosts m0 vs) k st.data w st1 →
      TreeAt g m0 (takeLevel B t N) (2624 + 24 * t.val) N t st1.data ∧ EsAt st1.data.dmem V0.ptr xs := fun {st1 w} g1 g2 g3 g4 G ↦ by
    obtain ⟨-, f1, q1, -, -, w1⟩ := G.live g3
    rw [g1] at q1
    rw [g2] at w1
    have h1 := w1.1 c 24 rfl
    rw [BitVec.add_zero] at h1
    have := header H hN (by omega) P.kept (fun x hx ↦ mid _ (tree_mem t x hx)) ((trees_nodup (g := g) (by rw [← List.append_assoc]; exact own_nodup P.kept)).1 t) tree (FrSame.into (fun _ _ _ ↦ rfl) f1 g4)
      (fun q h2 h3 ↦ q1 q h2 fun p hp' b n hb hx ↦ by
        rw [List.mem_singleton.mp hp'] at hb hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c, 24) = some (b, n) from hb))
        exact h3 ((inRange_iff cs.noWrap).mpr (by simp only at hx ⊢; omega))) h1 (w1.2.1 c 24 rfl) (w1.2.2.1 c 24 rfl)
    exact ⟨this.1, this.2 N (by omega) xs hlc x2⟩
  -- the registers that stay
  have lv : ∀ {st1 : MachineState}, AllOf (fun p ↦ reg st1.data p.1 = p.2.eval ((atH t.val).envAt k (ghosts m0 vs) st.data)) (liveH t.val) → ∀ p ∈ live t.val, reg st1.data p.1 = reg st.data p.1 := fun {st1} h p hp' ↦ by
    obtain ⟨g1, ⟨g2, g3, -⟩ | ⟨g3, -⟩⟩ := live_mem t.val ht p hp'
    · rw [g2]; exact (mem_of_allOf h g3).trans h15.symm
    · have := mem_of_allOf h g3
      rw [g1] at this
      exact this
  -- the end
  have fin : ∀ {st1 st2 : MachineState} {f σ1} {a1 a2 : List (BitVec 64 × Nat)} (V : Buf) {σ2 : RtState} (P1 : Path' L hold h0 lines f a1 a2 σ1 pv sp bytes st1.data) (F1 : FrSame m0 padL st.data.dmem st1.data.dmem)
      (T1 : TreeAt g m0 (takeLevel B t N) (2624 + 24 * t.val) N t st1.data) (P2 : Path' padL (treesOf (takeLevel B t N) g ++ l2) st1.data lines (depth m0) (treesOf (takeLevel B t N) g) (V.block 24 ++ l2) σ2 pv sp bytes st2.data),
      st2.pc = Host.addrOf (k + (new t.val).j) → EsAt st2.data.dmem V.ptr (xs ++ List.replicate (pad xs.length) 1) → xs.length + pad xs.length ≤ V.cap → V.cap < 2 ^ 59 → V.ptr ≠ 0 → V.ptr.toNat % 8 = 0 → FW m0 st2.data 1472 V.cap →
      FW m0 st2.data 1480 V.ptr.toNat → reg st2.data (new t.val).rR = BitVec.ofNat 64 (xs.length + pad xs.length) → (∀ p ∈ live t.val, reg st2.data p.1 = reg st.data p.1) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2 :=
    fun V σ2 P1 F1 T1 P2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ↦ cont _ σ2 V xs h1 (join P1 P2 hh hL) y h2 h3 h4 h5 h6 h7 h8 h9 (T1.keep (by
      have a := (P2.frame.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * t.val) (k := 24) (by omega)
      rwa [off, ← gf_add] at a) P2.own fun x hx ↦ List.mem_append_left _ (tree_mem t x hx)) (F1.into P2.frame (by decide)) h10 h11
  have nin : ∀ {V : Buf} {m : MachineData} {σ2 : RtState}, KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ2 lines (V.block 24 ++ (treesOf (takeLevel B t N) g ++ pv.block 1 ++ l2)) m → ∀ x ∈ V.block 24, x ∉ treesOf (takeLevel B t N) g ++ l2 :=
    fun hk x hx hx' ↦ (List.nodup_append.mp (own_nodup hk)).2.2 x hx x ((List.mem_append.mp hx').elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)) rfl
  refine P.want H (psIn g m0) hp (c := ((B.outer t).ptr, 24 * (B.outer t).cap)) (h_ok t.val ht) (List.all_eq_true.mpr fun w hw ↦ by
      have := List.all_eq_true.mp hst w hw
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
      exact this.imp_right fun h ↦ ⟨h.1, within_trans h.2 hL⟩) hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact cs) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun p hp' ↦ ?_)
    (fun _ h ↦ by cases h) (bounds_ok H hrs (bs := [(1472, 16)]) (by decide)) (.inr ⟨List.mem_append_left _ bt, ho _ bo⟩) (fun w hw' p hp' b' n' hb' q hq ↦ ?_) hs
    ⟨fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, fun st1 G hs1 hlv ↦ ?_, trivial⟩
  · simp only [atH, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    exacts [(P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hax, h15]
  · simp only [atH, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · rw [b1, BitVec.add_zero]; exact .ofNat (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt x1.cap)
    · rw [b1]; exact .of (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt x1.ptr) rfl
    · rw [b1]; exact .ofNat (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt x1.len)
  · rw [List.mem_singleton.mp hp']
    show BinOp.add.apply .W64 (B.outer t).ptr (BinOp.mul.apply .W64 (BitVec.ofNat 64 (3 * N)) (BitVec.ofNat 64 8)) = Env.base _ 1 + BitVec.ofInt 64 0
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, mul64, ← BitVec.ofNat_mul, add64]
    exact congrArg (fun n ↦ (B.outer t).ptr + BitVec.ofNat 64 n) (by omega)
  · have e : p = (1, 0, 24) := by
      simp only [wantsH, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> exact List.mem_singleton.mp hp'
    subst e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c, 24) = some (b', n') from hb'))
    have := (inRange_iff cs.noWrap).mp hq
    exact (inRange_iff lo.2.1).mpr (by simp only at this ⊢; omega)
  · -- nothing is missing
    have hz : pad xs.length = 0 := of_decide_eq_true (e2.symm.trans G.conds.1)
    obtain ⟨T1, E1⟩ := key rfl rfl rfl (by rfl) G
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    refine fin V0 P1 (FrSame.into (fun _ _ _ ↦ rfl) f1 (by rfl)) T1 (Path.start (P1.kept.perm ((hperm2 V0).trans hperm)) P1.tr fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_right _ hb))
      (G.stop _ rfl) (by rw [hz]; exact (List.append_nil xs).symm ▸ E1) (by rw [hz]; exact hlc) hV0 x1.ne x1.aligned (word_nat (by omega) w1.1) w1.2.1
      (r1.1.trans (round_eval l0 (by omega) rfl)) (lv (allOf_of_forall fun p hp' ↦ mem_of_allOf r1 (.tail _ (List.mem_append_right _ hp')))) hs1
  · -- the buffer grows
    have hg : V0.cap - xs.length < pad xs.length := of_decide_eq_true (e3.symm.trans G.conds.1)
    obtain ⟨T1, E1⟩ := key rfl rfl rfl (by rfl) G
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have w1472 : FW m0 st1.data 1472 V0.cap := word_nat (by omega) (mem_of_allOf w1 (.head _))
    have w1480 : FW m0 st1.data 1480 V0.ptr.toNat := mem_of_allOf w1 (.tail _ (.head _))
    have w1488 : FW m0 st1.data 1488 xs.length := word_nat (by omega) (mem_of_allOf w1 (.tail _ (.tail _ (.head _))))
    have hst1 := G.stop _ rfl
    refine vec_step H (z := 24) (len := xs.length) (n := pad xs.length) (o := 1472) (b := V0) (l := treesOf (takeLevel B t N) g ++ pv.block 1 ++ l2) (by decide) hres hSr (P1.kept.perm hperm) w1472 w1480 (by decide) hlc (by omega)
      (by show _ < _; omega) hst1.1 (r1.1.trans (frame_ptr H hrs 1472)) (by rw [r1.2.1]; exact ofNat_word (by omega)) (by rw [r1.2.2.1, e1]; exact ofNat_word (by omega)) (by rw [r1.2.2.2.1]; rfl) (by rw [r1.2.2.2.2.1]; rfl) hs1 stop
      fun st2 σ2 V1 hk2 ha2 hcap2 hz2 hal2 wc2 wp2 hby2 ↦ ?_
    have pin : ∀ b ∈ pv.block 1, b ∈ treesOf (takeLevel B t N) g ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
    have T2 := tr_after H (psIn g m0) hop P1.tr hk2 ha2 fun b hb ↦ ⟨List.mem_append_right _ (pin b hb), pin b hb⟩
    have P2 : Path' padL (treesOf (takeLevel B t N) g ++ l2) st1.data lines (depth m0) (treesOf (takeLevel B t N) g) (V1.block 24 ++ l2) σ2 pv sp bytes st2.data :=
      ⟨hk2.perm (hperm2 V1), ha2.regs .rbp rfl, ha2.regs .r13 rfl, FrSame.into (fun _ _ _ ↦ rfl) ha2.frame (by decide), fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_right _ hb),
        ha2.blocks.sub fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _), T2⟩
    have bv1 : (V1.ptr, 24 * V1.cap) ∈ V1.block 24 := by rw [Buf.block, ite_eq_right (by omega)]; exact List.mem_singleton_self _
    have l1v := own_live hk2 (List.mem_append_left _ bv1)
    have E2 : EsAt st2.data.dmem V1.ptr xs := es_copy E1 (by have := l1v.2.1; unfold NoWrap at this ⊢; simp only at this; omega) hby2
    -- back in the code
    have w160 : ∃ v, FW m0 st2.data 160 v ∧ (t.val ≠ 0 → BitVec.ofNat 64 v = reg st.data .rdi) := by
      by_cases h0 : t.val = 0
      · exact ⟨_, ⟨fun i hi ↦ hk2.stk_map H (by rw [← gf_add]; exact gf_slot H (by omega)), rfl⟩, fun h ↦ absurd h0 h⟩
      · refine ⟨(reg st.data .rdi).toNat, ha2.frame.word rfl (by decide) (mem_of_allOf w1 (x := (160, .reg .rdi)) (List.mem_append_right _ (by rw [ite_eq_right h0]; exact List.mem_singleton_self _))), fun _ ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
    obtain ⟨v, v1, v2⟩ := w160
    have a128 : FW m0 st2.data 128 n := ha2.frame.word rfl (by decide) (f1.word (by rfl) (by decide) h128)
    have hrs2 : (atGrown t.val).regions (ghosts m0 [0, 0, BitVec.ofNat 64 xs.length, BitVec.ofNat 64 n, BitVec.ofNat 64 v]) = frameReg m0 :: [] := rfl
    refine P2.want H (psIn g m0) hp (c := (0, 0)) (grown_ok t.val ht) (stays_ok t.val ht).2.1 hrs2 (fun _ h ↦ by cases h) .nil (ha2.pc.trans hst1.2) (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (.inl rfl) (fun w hw' p hp' ↦ by rw [List.mem_singleton.mp hw'] at hp'; cases hp') ha2.reach ⟨fun st3 G3 hs3 hlv3 ↦ ?_, trivial⟩
    · rw [List.mem_singleton.mp hp']; exact (hk2.rsp.trans H.gf0.symm).trans (frame_ptr H hrs2 0).symm
    · simp only [atGrown, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      exacts [frame_in H hrs2 (.ofNat (ha2.frame.word rfl (by decide) w1488)), frame_in H hrs2 (.ofNat a128), frame_in H hrs2 (.ofNat v1)]
    obtain ⟨P3, s3⟩ := hlv3 rfl
    obtain ⟨-, f3, -, r3, -, -⟩ := G3.live rfl
    have E3 : EsAt st3.data.dmem V1.ptr xs := Ag.es E2 fun i hi ↦ s3 _ (hk2.own_stk H (List.mem_append_left _ bv1) (inRange_lt' (by simp only; omega))) fun h ↦ absurd rfl h
    refine fill H hp Ro hT ht (by omega) hpad.1 P3 (by decide) (b := V1) (List.mem_append_right _ (List.mem_append_left _ bv1)) (nin hk2 _ bv1) hcap2 (by omega) (fun _ ↦ by omega) (f3.word rfl (by decide) wp2) E3
      r3.1 (r3.2.1.trans ((ha2.regs .r12 rfl).trans r1.2.2.2.2.2.2.2.1)) (r3.2.2.1.trans ((ha2.regs _ (new_saved t.val ht).2).trans (r1.2.2.2.2.2.2.1.trans e1))) (G3.stop _ rfl) hs3 fun st4 hpc4 P4 f4 E4 rr4 lv4 hs4 ↦ ?_
    refine fin V1 P1 (FrSame.into (fun _ _ _ ↦ rfl) f1 (by rfl)) T1 P4 hpc4 E4 hcap2 (by omega) l1v.2.2.1 hal2 (f4.word rfl (by decide) (f3.word rfl (by decide) wc2)) (f4.word rfl (by decide) (f3.word rfl (by decide) wp2)) rr4 (fun p hp' ↦ (lv4 p hp').trans ?_) hs4
    have r3' := fun {p} (hp : p ∈ if t.val = 0 then [(Reg64.r15, Sym.reg .r15)] else if t.val = 1 then [(.r15, .reg .r15), (.rdi, .var 22)] else [(.r14, .var 21), (.rdi, .var 22)]) ↦ mem_of_allOf r3 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp))))))
    obtain ⟨-, ⟨g2, g3, g4⟩ | ⟨-, ⟨g2, g4⟩ | ⟨g2, g4⟩⟩⟩ := live_mem t.val ht p hp'
    · rw [g2]
      have q1 := r3' (p := (.r15, .reg .r15)) (by split; exact .head _; rw [ite_eq_left (by omega)]; exact .head _)
      have q2 := mem_of_allOf r1 (List.mem_append_right _ (List.mem_filter.mpr ⟨g3, by decide⟩))
      exact q1.trans ((ha2.regs .r15 rfl).trans (q2.trans h15.symm))
    · rw [g2]
      exact (r3' (p := (.r14, .var 21)) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact .head _)).trans (h14 g4).symm
    · rw [g2]
      exact (r3' (p := (.rdi, .var 22)) (by rw [ite_eq_right g4]; split <;> exact .tail _ (.head _))).trans (v2 g4)
  · -- there is room
    have hz : pad xs.length ≠ 0 := of_decide_eq_false (e2.symm.trans G.conds.2.1)
    have hg : ¬ V0.cap - xs.length < pad xs.length := of_decide_eq_false (e3.symm.trans G.conds.1)
    obtain ⟨T1, E1⟩ := key rfl rfl rfl (by rfl) G
    obtain ⟨P1, -⟩ := hlv rfl
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    have P2 : Path' padL (treesOf (takeLevel B t N) g ++ l2) st1.data lines (depth m0) (treesOf (takeLevel B t N) g) (V0.block 24 ++ l2) σ' pv sp bytes st1.data :=
      Path.start (P1.kept.perm ((hperm2 V0).trans hperm)) P1.tr fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
    have bv1 : (V0.ptr, 24 * V0.cap) ∈ V0.block 24 := by rw [bv]; exact List.mem_singleton_self _
    have w1472 : FW m0 st1.data 1472 V0.cap := word_nat (by omega) w1.1
    refine fill H hp Ro hT ht (by omega) hpad.1 P2 (by decide) (b := V0) (List.mem_append_right _ (List.mem_append_left _ bv1)) (nin (P1.kept.perm hperm) _ bv1) (by omega) hV0 (fun _ ↦ by omega) w1.2.1 E1
      r1.1 r1.2.1 (r1.2.2.1.trans e1) (G.stop _ rfl) hs1 fun st4 hpc4 P4 f4 E4 rr4 lv4 hs4 ↦ ?_
    exact fin V0 P1 (FrSame.into (fun _ _ _ ↦ rfl) f1 (by rfl)) T1 P4 hpc4 E4 (by omega) hV0 x1.ne x1.aligned (f4.word rfl (by decide) w1472) (f4.word rfl (by decide) w1.2.1) rr4
      (fun p hp' ↦ (lv4 p hp').trans (lv (allOf_of_forall fun p hp' ↦ mem_of_allOf r1 (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ hp')))))) p hp')) hs4

end

#guard_axioms take

end ProverAsm.Bus.X64.Products.Two
