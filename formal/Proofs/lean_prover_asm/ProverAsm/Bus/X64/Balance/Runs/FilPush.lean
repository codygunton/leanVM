module

public import ProverAsm.Bus.X64.Balance.Runs.FilTerm
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A window's block is pushed to `filled` in `leaf::prove_balance` (directives 2164 to 1985)

`Aft`: `filled` has the blocks `fs`, and window `j`'s pair is read. `fil_push`: one block more, in general. `fil_grow`: the buffer after `grow_one`. `win_end` is the end of a delta (2164): it is pushed (`push_store`), or it has as many terms as block `j + 1`, and the clone of that block is made (2187 to 2216, `Cln`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt limbW_add filledOf filledOf_length filledOf_take_succ dts dts_all deltaOf nextOf)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- **`filled` has the blocks `fs`** in window `j`, whose two pointers are read: the pointer to the next pair is at `104`. -/
structure Aft [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (fs : List LeafBlock) (j : Nat)
    (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  fil : Fil c bs buf own1 lines d1 js ps fb ft fs X m
  pair : FW c m 104 (off ps.1 (8 * (j + 1))).toNat
  left : FW c m 608 (js.length - j)

/-- **The words of a block to push**: its terms are in the buffer `q`, and its constant part has the limbs in the frame at `o0`, `o1` and in the register `r`. -/
structure Loose [Kraken.Labels] (c : Call) (b : LeafBlock) (q : BitVec 64 × Nat) (o0 o1 : Nat) (r : Reg64) (m : MachineData) : Prop where
  terms : TermsIn m.dmem q.1 b.terms
  le : b.terms.size ≤ q.2
  ok : q.1 ≠ 0 ∧ q.1.toNat % 8 = 0
  side : FW c m 64 b.side ∧ b.side < 2 ^ 64
  offset : FW c m 72 b.offset ∧ b.offset < 2 ^ 64
  kappa : FW c m 80 b.kappa ∧ b.kappa < 2 ^ 64
  rows : FW c m 88 b.rows ∧ b.rows < 2 ^ 64
  l0 : FW c m o0 (limbW b.constPart 0)
  l1 : FW c m o1 (limbW b.constPart 1)
  l2 : reg m r = BitVec.ofNat 64 (limbW b.constPart 2)

/-- **The clone of block `j + 1` is made** (directive 2216), in the buffer `q`, beside the delta's buffer `dv`. -/
structure Cln [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (j : Nat) (q dv : BitVec 64 × Nat)
    (m : MachineData) : Prop where
  aft : Aft c bs buf own1 lines d1 js ps fb ft ((filledOf (blksOf bs js)).take (j + 1)) j (vb 48 q ++ vb 48 dv) m
  loose : Loose c (sBlk bs js (j + 1)) q 32 40 .r13 m
  size : q.2 = (sBlk bs js (j + 1)).terms.size
  cap : FW c m 16 dv.2
  r15 : reg m .r15 = BitVec.ofNat 64 (sBlk bs js (j + 1)).terms.size
  r14 : reg m .r14 = q.1
  rbx : reg m .rbx = dv.1

/-- The frame words that the end of a window writes before it pushes. -/
def gL : List (Nat × Nat) := [(0, 0), (8, 48), (64, 96), (104, 112), (2080, 2096)]

/-- `filled`'s blocks without its buffer. -/
def tmBlocks (ft : Nat → BitVec 64 × Nat) (n : Nat) : List (BitVec 64 × Nat) := (List.range n).flatMap fun j ↦ vb 48 (ft j)

end

public section

section
variable {d d' : DataMem} {a a' p p' tp : BitVec 64} {b : LeafBlock} {fb fb' q : BitVec 64 × Nat} {ft : Nat → BitVec 64 × Nat} {fs : List LeafBlock}

/-- A block whose 88 bytes move, and whose terms stay. -/
theorem lb_moved (h : LeafBlockAt d a tp b) (hm : Moved d d' a a' 88) (ht : Moved d d' tp tp (48 * b.terms.size)) : LeafBlockAt d' a' tp b := by
  obtain ⟨⟨⟨cap, u0, u1, u2, hr⟩, h2⟩, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨⟨⟨cap, (hm.head (by decide)).usize u0, (hm.sub (by decide)).usize u1, (hm.sub (by decide)).usize u2, hr⟩, TermsIn.move h2 ht⟩, (hm.sub (by decide)).usize h3, (hm.sub (by decide)).usize h4, (hm.sub (by decide)).usize h5, (hm.sub (by decide)).usize h6,
    (hm.sub (o := 56) (k := 24) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h7, (hm.sub (o := 80) (k := 1) (by decide)).bytes (Nat.le_refl 1) h8⟩

/-- The blocks of `filled` after its buffer moved. -/
theorem blocks_moved (h : LeafBlocksAt d p fb ft fs) (hv : VecOf d' p' fb' fs.length) (hw : NoWrap fb'.1 (88 * fb'.2)) (hm : Moved d d' fb.1 fb'.1 (88 * fs.length)) (ht : ∀ i, i < fs.length → Moved d d' (ft i).1 (ft i).1 (48 * (ft i).2)) : LeafBlocksAt d' p' fb' ft fs :=
  ⟨hv, hw, fun j hj ↦ by
    obtain ⟨h1, h2, h3⟩ := h.2.2 j hj
    have hm : Moved d d' (off fb.1 (88 * j)) (off fb'.1 (88 * j)) 88 := hm.sub (by omega)
    exact ⟨lb_moved h1 hm ((ht j hj).head (by omega)), (hm.head (by decide)).usize h2, h3⟩⟩

/-- The blocks of `filled` and one more. -/
theorem blocks_push (h : LeafBlocksAt d p fb ft fs) (hv : VecOf d' p' fb (fs.length + 1)) (hm : Moved d d' fb.1 fb.1 (88 * fs.length)) (ht : ∀ i, i < fs.length → Moved d d' (ft i).1 (ft i).1 (48 * (ft i).2)) (hb : LeafBlockAt d' (off fb.1 (88 * fs.length)) q.1 b)
    (hc : UsizeAt d' (off fb.1 (88 * fs.length)) q.2) (hq : b.terms.size ≤ q.2) : LeafBlocksAt d' p' fb (setAt ft fs.length q) (fs ++ [b]) := by
  refine ⟨by rw [List.length_append]; exact hv, h.2.1, fun j hj ↦ ?_⟩
  by_cases h0 : j < fs.length
  · obtain ⟨h1, h2, h3⟩ := h.2.2 j h0
    have hm : Moved d d' (off fb.1 (88 * j)) (off fb.1 (88 * j)) 88 := hm.sub (by omega)
    rw [List.getElem_append_left h0, setAt_lt h0]
    exact ⟨lb_moved h1 hm ((ht j h0).head (by omega)), (hm.head (by decide)).usize h2, h3⟩
  · obtain rfl : j = fs.length := by simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega
    rw [List.getElem_concat_length rfl, setAt_same]
    exact ⟨hb, hc, hq⟩

end

theorem alloc2204 : (2204, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel
theorem free_symF : "free" ∈ runtimeSyms := by decide +kernel

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb dv q : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own1 X : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {σ' : RtState} {js : List Nat} {j : Nat} {fs : List LeafBlock} {b : LeafBlock}
  {R : MachineState → Prop}

theorem mul88_eval {env : Env} {v w : Sym} {p : BitVec 64} {n : Nat} (h : v.eval env = p) (hw : w.eval env = BitVec.ofNat 64 n) : (Sym.bin .add .W64 v (mul88 w)).eval env = off p (88 * n) := by
  simp only [mul88, Sym.eval, h, hw, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq]
  rw [show (88#64) = BitVec.ofNat 64 88 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- `filled`'s buffer, and the blocks beside it. -/
theorem fb_ne (hb : Body c σ' lines (X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 0 m) (h0 : fb.2 ≠ 0) : (fb.1, 88 * fb.2) ∈ X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) ∧
    ∀ b' ∈ X ++ tmBlocks ft fs.length ++ (vb 8 ps ++ own1), b' ∈ X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) ∧ b' ≠ (fb.1, 88 * fb.2) := by
  have e : X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) = X ++ (fb.1, 88 * fb.2) :: (tmBlocks ft fs.length ++ (vb 8 ps ++ own1)) := by
    rw [lbBlocks, vb_pos h0, tmBlocks]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnd := ProverAsm.Whir.Open.own_nodup hb.call
  rw [e] at hnd ⊢
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
  refine ⟨List.mem_append_right _ List.mem_cons_self, fun b' hb' ↦ ?_⟩
  rw [List.append_assoc] at hb'
  rcases List.mem_append.mp hb' with h | h
  · exact ⟨List.mem_append_left _ h, n3 b' h _ List.mem_cons_self⟩
  · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ h), fun e ↦ (List.nodup_cons.mp n2).1 (e ▸ h)⟩

omit [Host] in
theorem tm_mem {i n : Nat} (hi : i < n) {x : BitVec 64 × Nat} (hx : x ∈ vb 48 (ft i)) : x ∈ tmBlocks ft n := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩

/-- **A block is pushed**: a walk wrote it to `filled`'s next slot, and `filled`'s length. -/
theorem fil_push {X0 : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} (h : Fil c bs buf own1 lines d1 js ps fb ft fs X0 m) (hr : fs.length < fb.2) (hb : Body c σ' lines (vb 48 q ++ X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 0 m')
    (hs : ∀ keep, (∀ b' ∈ keep, b' ∈ vb 48 q ++ X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) ∧ b' ≠ (fb.1, 88 * fb.2)) → Stay c L ((balancePs c.m0, 288) :: keep) m m')
    (ho : ∀ i, i < 88 * fb.2 → (i < 88 * fs.length ∨ 88 * fs.length + 88 ≤ i) → m'.dmem.get? (fb.1 + BitVec.ofNat 64 i) = m.dmem.get? (fb.1 + BitVec.ofNat 64 i)) (hc : (clear L 96 && clear L 160) = true) (hc0 : clear L 2080 8 = true) (hc1 : clear L 2088 8 = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) (hl : FW c m' 2096 (fs.length + 1)) (hlb : LeafBlockAt m'.dmem (off fb.1 (88 * fs.length)) q.1 b) (hcap : UsizeAt m'.dmem (off fb.1 (88 * fs.length)) q.2) (hq : b.terms.size ≤ q.2) :
    Fil c bs buf own1 lines d1 js ps fb (setAt ft fs.length q) (fs ++ [b]) X m' := by
  have ht := hs _ (fb_ne (X := vb 48 q ++ X) hb (by omega)).2
  obtain ⟨⟨⟨cap, u0, u1, u2, hr1, hr2, hr3⟩, u3⟩, hw, -⟩ := id h.at_
  have f0 : FW c m 2080 fb.2 := ProverAsm.Bus.X64.wordAt_of_usizeAt u3
  have f1 : FW c m 2088 fb.1.toNat := by rw [bf_off] at u1; exact ProverAsm.Bus.X64.wordAt_of_usizeAt u1
  have f0 := ht.fw f0 hc0 (by decide)
  have f1 := ht.fw f1 hc1 (by decide)
  have hc' : cap = fb.2 := by rw [← usize_word u0, usize_word u3]
  have hp : (X ++ lbBlocks fb (setAt ft fs.length q) (fs ++ [b]).length ++ (vb 8 ps ++ own1)).Perm (vb 48 q ++ X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := by
    rw [show (fs ++ [b]).length = fs.length + 1 by simp]
    refine List.Perm.append_right _ ?_
    refine (List.Perm.append_left X lbBlocks_push).trans ?_
    rw [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  refine ⟨h.held.keep (hb.perm hp) ⟨ht.fr, ht.own.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)⟩ hc hL, ?_, by simp⟩
  refine blocks_push h.at_ (vecOf_words f0 f1 hl (by omega) (by omega) ⟨hr3.1, hr3.2⟩) (fun i hi ↦ ho i (by omega) (by omega)) (fun i hi ↦ ?_) hlb hcap hq
  exact Eqs.moved (ht.held (held_vb (b := ft i) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (tm_mem hi hx)))) (Nat.le_refl _)))

/-- **`filled`'s buffer grows**: `grow_one` from a call of the code, or a refused allocation. -/
theorem fil_grow (C : GrpCtx k Sr c bs buf own1 d1 s0) (hL : FilLib c Sr) (h : Fil c bs buf own1 lines d1 js ps fb ft fs X m) (hfull : fs.length = fb.2) (t1 : Stay c gL ((balancePs c.m0, 288) :: (X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1))) m st.data)
    (b1 : Body c σ' lines (X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 8 st.data) (p1 : st.pc = Kraken.label! ProverAsm.Contract.Bus.BalanceCallees.leafBlockGrowOneLabel) (hdi : reg st.data .rdi = bf c.m0 2080) (f0 : FW c st.data 2080 fb.2) (f1 : FW c st.data 2088 fb.1.toNat) (f2 : FW c st.data 2096 fs.length) (hs : Reaches s0 st)
    (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ fb' st2, st2.pc = retOf st.data → Fil c bs buf own1 lines d1 js ps fb' ft fs X st2.data → fs.length < fb'.2 → Stay c [(2080, 2096)] ((balancePs c.m0, 288) :: (X ++ (vb 8 ps ++ own1))) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  have hpos := h.pos
  have e : ∀ fb' : BitVec 64 × Nat, (X ++ lbBlocks fb' ft fs.length ++ (vb 8 ps ++ own1)).Perm (vb 88 fb' ++ (X ++ tmBlocks ft fs.length ++ (vb 8 ps ++ own1))) := fun fb' ↦ by
    rw [lbBlocks, tmBlocks]
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _ List.perm_append_comm))
  have hm : (fb.1, 88 * fb.2) ∈ X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (vb_mem (by omega))))
  have hlt := (ProverAsm.Whir.Open.own_live b1.call hm).2.2.2.1
  simp only at hlt
  refine (b1.perm (e fb).symm).growOne (size := 88) (o := 2080) (ts := fb) C.jobs block_grow_callee hL.block C.entry (by omega) p1 (by decide) hdi f0 f1 (by omega) hs hR fun σ2 fb' st2 p2 b2 t2 r2 z1 z2 hc h0 h8 hmv s2 ↦ ?_
  have b2' := b2.perm (e fb')
  have up : ∀ x ∈ (balancePs c.m0, 288) :: (X ++ tmBlocks ft fs.length ++ (vb 8 ps ++ own1)), x ∈ (balancePs c.m0, 288) :: (X ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := fun x hx ↦ by
    simp only [lbBlocks, tmBlocks, List.mem_cons, List.mem_append] at hx ⊢
    tauto
  have t12 : Stay c gL ((balancePs c.m0, 288) :: (X ++ tmBlocks ft fs.length ++ (vb 8 ps ++ own1))) m st2.data := (⟨t1.fr, t1.own.sub up⟩ : Stay c gL _ _ _).more t2 (fun _ h ↦ h) (by decide)
  have f3 := t2.fw f2 (by decide) (by decide)
  refine cont fb' st2 p2 ⟨h.held.keep b2' ⟨t12.fr, t12.own.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)⟩ (by decide) (by decide), ?_, hpos⟩ (by rw [hc]; omega)
    ⟨t2.fr, t2.own.sub fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto⟩ r2 s2
  have hfb : (fb'.1, 88 * fb'.2) ∈ X ++ lbBlocks fb' ft fs.length ++ (vb 8 ps ++ own1) := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (vb_mem (by omega))))
  have e1 : Eqs m.dmem st.data.dmem fb.1 (88 * fb.2) := t1.held (.inr ⟨_, List.mem_cons_of_mem _ hm, rfl, Nat.le_refl _⟩)
  refine blocks_moved h.at_ (vecOf_words z1 z2 f3 (by omega) (by omega) ⟨h0, h8⟩) (ProverAsm.Whir.Open.own_live b2'.call hfb).2.1 (fun i hi ↦ (hmv i (by omega)).trans (e1 i (by omega))) fun i hi ↦ ?_
  exact Eqs.moved (t12.held (held_vb (b := ft i) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (tm_mem hi hx)))) (Nat.le_refl _)))

/-- `filled`'s `Vec` in the frame. -/
theorem Fil.hdr (h : Fil c bs buf own1 lines d1 js ps fb ft fs X m) : FW c m 2080 fb.2 ∧ FW c m 2088 fb.1.toNat ∧ FW c m 2096 fs.length ∧ fs.length ≤ fb.2 ∧ fb.2 < 2 ^ 57 := by
  obtain ⟨⟨⟨cap, u0, u1, u2, hr1, hr2, hr3⟩, u3⟩, hw, -⟩ := id h.at_
  have hc' : cap = fb.2 := by rw [← usize_word u0, usize_word u3]
  have hpos := h.pos
  obtain ⟨σ1, hb⟩ := h.held.body
  have hlt := (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (vb_mem (b := fb) (k := 88) (by omega)))))).2.2.2.1
  simp only at hlt
  rw [bf_off] at u1 u2
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt u3, ProverAsm.Bus.X64.wordAt_of_usizeAt u1, ProverAsm.Bus.X64.wordAt_of_usizeAt u2, by omega, by omega⟩

/-- **The block that a walk wrote** to its region `r`, from its parts. -/
theorem slot_block {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st2 : MachineState} {x : BitVec 64} {rs : List (BitVec 64 × Nat)} {r : Nat} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Sym} (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) (hx : ∀ o, adr c rs r o = off x o) (hr : 1 ≤ r ∧ r ≤ rs.length)
    (h : (hasWord A lf.S r 0 v0 && (hasWord A lf.S r 8 v1 && (hasWord A lf.S r 16 v2 && (hasWord A lf.S r 24 v3 && (hasWord A lf.S r 32 v4 && (hasWord A lf.S r 40 v5 && (hasWord A lf.S r 48 v6 && (hasWord A lf.S r 56 v7 && (hasWord A lf.S r 64 v8 && hasWord A lf.S r 72 v9))))))))) = true)
    (e0 : v0.eval (A.envAt k g st.data) = BitVec.ofNat 64 q.2) (e1 : v1.eval (A.envAt k g st.data) = q.1) (e2 : v2.eval (A.envAt k g st.data) = BitVec.ofNat 64 b.terms.size) (e3 : v3.eval (A.envAt k g st.data) = BitVec.ofNat 64 b.side) (e4 : v4.eval (A.envAt k g st.data) = BitVec.ofNat 64 b.offset)
    (e5 : v5.eval (A.envAt k g st.data) = BitVec.ofNat 64 b.kappa) (e6 : v6.eval (A.envAt k g st.data) = BitVec.ofNat 64 b.rows) (e7 : v7.eval (A.envAt k g st.data) = BitVec.ofNat 64 (limbW b.constPart 0)) (e8 : v8.eval (A.envAt k g st.data) = BitVec.ofNat 64 (limbW b.constPart 1)) (e9 : v9.eval (A.envAt k g st.data) = BitVec.ofNat 64 (limbW b.constPart 2))
    (hq : q.2 < 2 ^ 63) (hle : b.terms.size ≤ q.2) (ok : q.1 ≠ 0 ∧ q.1.toNat % 8 = 0) (h3 : b.side < 2 ^ 64) (h4 : b.offset < 2 ^ 64) (h5 : b.kappa < 2 ^ 64) (h6 : b.rows < 2 ^ 64) (h80 : st2.data.dmem.get? (off x 80) = some (if b.onto then 1 else 0)) (ht : TermsIn st2.data.dmem q.1 b.terms) :
    LeafBlockAt st2.data.dmem x q.1 b ∧ UsizeAt st2.data.dmem x q.2 := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := h
  have g : ∀ {o : Nat} {v : Sym}, hasWord A lf.S r o v = true → WordAt st2.data.dmem (off x o) 8 (v.eval (A.envAt k g st.data)).toNat := fun h ↦ by rw [← hx]; exact W.word hl h (by omega) hr.2
  have w0 := g w0
  have w1 := g w1
  have w2 := g w2
  have w3 := g w3
  have w4 := g w4
  have w5 := g w5
  have w6 := g w6
  have w7 := g w7
  have w8 := g w8
  have w9 := g w9
  rw [e0, off_zero] at w0
  rw [e1] at w1
  rw [e2] at w2
  rw [e3] at w3
  rw [e4] at w4
  rw [e5] at w5
  rw [e6] at w6
  rw [e7] at w7
  rw [e8] at w8
  rw [e9] at w9
  have u0 := uw w0 (by omega)
  exact ⟨lb_of_words u0 hq hle ok w1 (uw w2 (by omega)) (uw w3 h3) (uw w4 h4) (uw w5 h5) (uw w6 h6) (fun i hi ↦ match i, hi with | 0, _ => uw w7 (limbW_lt _ _) | 1, _ => uw w8 (limbW_lt _ _) | 2, _ => uw w9 (limbW_lt _ _)) (one_byte h80) ht, u0⟩

/-- **The delta is pushed** where there is room (1971 to 1985). -/
theorem push_store (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : Aft c bs buf own1 lines d1 js ps fb ft fs j (vb 48 dv) st.data) (hr : fs.length < fb.2) (hl : Loose c b dv 16 24 .r14 st.data) (ho : b.onto = true) (e15 : reg st.data .r15 = BitVec.ofNat 64 fs.length) (e12 : reg st.data .r12 = BitVec.ofNat 64 dv.2)
    (ebx : reg st.data .rbx = dv.1) (e13 : reg st.data .r13 = BitVec.ofNat 64 b.terms.size) (hpc : st.pc = Host.addrOf (k + 1971)) (hs : Reaches s0 st)
    (cont : ∀ ft st', Aft c bs buf own1 lines d1 js ps fb ft (fs ++ [b]) j [] st'.data → st'.pc = Host.addrOf (k + 1985) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨z0, z1, z2, z3, z4⟩ := h.fil.hdr
  obtain ⟨σ1, hb⟩ := h.fil.held.body
  obtain ⟨hfm, hne⟩ := fb_ne hb (by omega)
  have hdv : dv.2 < 2 ^ 63 := by
    by_cases h0 : dv.2 = 0
    · rw [h0]; decide
    · have := (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_left _ (List.mem_append_left _ (vb_mem (k := 48) h0)))).2.2.2.1
      simp only at this
      omega
  have W : Walk k c _ _ _ _ flW _ _ := walkR (i := 1971) (rsN := [(18, 88)]) (regs := [(.r15, .var 19), (.r12, .var 20), (.rbx, .var 21), (.r13, .var 22), (.r14, .var 23)]) (words := [Whir.Rec.Kit.fw 2088 (.var 24), Whir.Rec.Kit.fw 64 (.var 25), Whir.Rec.Kit.fw 72 (.var 26), Whir.Rec.Kit.fw 80 (.var 27), Whir.Rec.Kit.fw 88 (.var 28), Whir.Rec.Kit.fw 16 (.var 29), Whir.Rec.Kit.fw 24 (.var 30)]) (ret := 0) (al := [(.bin .add .W64 (.var 24) (mul88 (.var 19)), 1, 0)]) (os := [16]) (vs := [off fb.1 (88 * fs.length), BitVec.ofNat 64 fs.length, BitVec.ofNat 64 dv.2, dv.1, BitVec.ofNat 64 b.terms.size, BitVec.ofNat 64 (limbW b.constPart 2), fb.1, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1)])
    hE C.placed (by omega) hb hpc (fun r hr' ↦ by obtain rfl := List.mem_singleton.mp hr'; exact ⟨Nat.zero_lt_succ 87, _, hfm, 88 * fs.length, rfl, show 88 * fs.length + 88 ≤ 88 * fb.2 by omega⟩) (List.pairwise_singleton _ _)
    ⟨rv e15, rv e12, rv ebx, rv e13, rv hl.l2, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv z1⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.side.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.offset.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.kappa.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.rows.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.l0)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.l1)⟩, trivial⟩
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (mul88_eval var_eval var_eval).trans (BitVec.add_zero _).symm) (by decide)
  refine W.go flW_walk hs fun lf st1 hlf hll hs1 ↦ ?_
  simp only [flWLf, wordsIn, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨l0, l1⟩, f1⟩, y1⟩, ws⟩ := hlf
  obtain ⟨b1, t1, o1, -⟩ := W.wrote (p := fb.1) (N := 88 * fb.2) (x := off fb.1 (88 * fs.length)) (n := 88) (j := 0) hll l1 (by decide) rfl hfm (by decide) rfl (by omega)
  have f1 := W.word hll f1 (by decide) (Nat.zero_le _)
  rw [add1_nat var_eval] at f1
  have y1 := W.byte hll y1 (by decide) (by rw [W.regions]; exact (by decide : 80 < 88))
  have t2 := t1 _ hne
  have ht : TermsIn st1.data.dmem dv.1 b.terms := hl.terms.move (Eqs.moved (t2.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) hl.le)))
  obtain ⟨hB, hU⟩ := slot_block (q := dv) (b := b) (r := 1) (x := off fb.1 (88 * fs.length)) W hll (fun _ ↦ rfl) ⟨Nat.le_refl _, Nat.le_refl 1⟩ (by simp only [Bool.and_eq_true]; exact ws) var_eval var_eval var_eval var_eval var_eval var_eval var_eval var_eval var_eval var_eval hdv hl.le hl.ok hl.side.2 hl.offset.2 hl.kappa.2 hl.rows.2
    (by rw [ho]; refine Eq.trans y1 ?_; simp only [Sym.eval]; rfl) ht
  have e0 : vb 48 dv ++ [] = vb 48 dv := List.append_nil _
  rw [← e0] at b1 t1
  exact cont _ st1 ⟨fil_push h.fil hr b1 t1 o1 (by decide) (by decide) (by decide) (by decide) (uwF f1 (by omega)) hB hU hl.le, t2.fw h.pair (by decide) (by decide), t2.fw h.left (by decide) (by decide)⟩ (at_pc hll (beq_iff_eq.mp l0)) hs1

end

end

end ProverAsm.Bus.X64.Balance.CutState
