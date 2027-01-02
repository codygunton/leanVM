module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltSum
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The three loops of the sum of a side's sizes in `leaf::prove_balance` (directives 955 to 1065)

- `kap_word`: a block's size, as a walk reads it. `SumAt.walked`: a round keeps the side's words.
- `sumB_all`: the loop over sixteen blocks, to one of the next two. `sumC_all`: over four blocks. `sumD_all`: over one block, to the head of the side's first block.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

/-- The registers of the four accumulators of the loop over sixteen blocks. -/
@[expose] public def accR : Nat → RegMm
  | 0 => .mm0
  | 1 => .mm1
  | 2 => .mm2
  | _ => .mm3

public section

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l i : Nat} {s0 st st2 : MachineState} {m m' : MachineData} {R : MachineState → Prop} {σ' : RtState}

omit [Host] in
/-- A multiple of `q` taken off. -/
theorem ofNat_neg {q x : Nat} (h : q ≤ x) (hq : q ≤ 2 ^ 64) : BitVec.ofNat 64 (2 ^ 64 - q) + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - q) := by
  rw [← BitVec.ofNat_add, show 2 ^ 64 - q + x = 2 ^ 64 + (x - q) by omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]

omit [Host] in
/-- A test that two small numbers differ. -/
theorem ne_word [Kraken.Labels] {env : Env} {a b : Sym} {x y : Nat} {t : Bool} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) (h : (SBool.not (eqC a b)).eval env = t) : decide (x ≠ y) = t := by
  cases t with
  | true =>
    have := ne_true h
    rw [ha, hb] at this
    exact decide_eq_true fun e ↦ this (by rw [e])
  | false =>
    have := congrArg BitVec.toNat (ne_false h)
    rw [ha, hb, nat64 hx, nat64 hy] at this
    exact decide_eq_false (not_not.mpr this)

omit [Host] in
/-- One lane, the others zero. -/
theorem lan1_of [Kraken.Labels] {env : Env} {v : Sym} {x : BitVec 512} (h : VecOk env [v] x) : Lan4 x ∧ lsum x = v.eval env := by
  have h0 := h 0 (by decide)
  have z : ∀ j, 1 ≤ j → 64 * j < 512 → lane64 x j = 0 := fun j h1 hj ↦ by
    rw [h j hj]
    unfold vlaneAt
    rw [List.getD_eq_default _ _ (by simpa using h1)]
    simp only [Sym.eval]
    rfl
  refine ⟨fun j h4 hj ↦ z j (by omega) hj, ?_⟩
  unfold lsum
  rw [h0, z 1 (by decide) (by decide), z 2 (by decide) (by decide), z 3 (by decide) (by decide)]
  show v.eval env + 0 + 0 + 0 = _
  simp

/-- **A block's size**, in a region that starts at block `i`. -/
theorem kap_word {own : List (BitVec 64 × Nat)} {δ : Nat} (hE : AtEntry c) (hb : Body c σ' lines own δ m) (hl : l < 3) {j : Nat} (h : i + j < (sideBlks c.a l).length) : WordAt m.dmem (off (off (sidePtr c l) (40 * i)) (24 + 40 * j)) 8 (BitVec.ofNat 64 (blkAt c.a l (i + j)).kappa).toNat := by
  have := un (blk_data hE hl h (fun q hq ↦ hb.inputs hE hq)).2.2.1
  rw [off_add] at this ⊢
  rwa [show 40 * i + (24 + 40 * j) = 40 * (i + j) + 24 by omega]

/-- **A round of a loop** keeps the side's words and registers. -/
theorem SumAt.walked (C : BltLib k Sr c s0) (h : SumAt c F s sp lines cols buf T l m) (hb : Body c σ' lines (bltOwn c F cols buf T (front c.a s l 0).length []) 0 m')
    (hs : Stay c [] ((balancePs c.m0, 288) :: bltOwn c F cols buf T (front c.a s l 0).length []) m m') (hr : ∀ r ∈ sdKs, reg m' r = reg m r) (ha : reg m' .rax = reg m .rax) (hx : reg m' .rbx = reg m .rbx) : SumAt c F s sp lines cols buf T l m' where
  at_ := ⟨h.at_.blt.walked C hb hs (by decide), (hr _ (by simp [sdKs])).trans h.at_.r9, (hr _ (by simp [sdKs])).trans h.at_.r10, (hr _ (by simp [sdKs])).trans h.at_.r11, (hr _ (by simp [sdKs])).trans h.at_.r14⟩
  pos := h.pos
  w104 := hs.fw h.w104 rfl (by decide)
  beta := (hs.eqs (n := 24) rfl (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.beta
  rax := ha.trans h.rax
  rbx := hx.trans h.rbx
  r12 := (hr _ (by simp [sdKs])).trans h.r12
  r15 := (hr _ (by simp [sdKs])).trans h.r15

set_option maxHeartbeats 1000000 in
/-- **A round of the loop over sixteen blocks.** -/
theorem sumB_step (C : BltLib k Sr c s0) (hl : l < 3) (h : SumB c F s sp lines cols buf T l i st.data) (hpc : st.pc = Host.addrOf (k + 955)) (hs : Reaches s0 st)
    (b : ∀ st2, SumB c F s sp lines cols buf T l (i + 16) st2.data → st2.pc = Host.addrOf (k + 955) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (e : ∀ st2, SumC c F s sp lines cols buf T l (i + 16) st2.data → st2.pc = Host.addrOf (k + 1026) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (d : ∀ st2, SumD c F s sp lines cols buf T l (i + 16) st2.data → st2.pc = Host.addrOf (k + 1052) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.at_.at_.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l 0).length []) 0 st.data := hB.body
  obtain ⟨n, en⟩ : ∃ n, n = (sideBlks c.a l).length := ⟨_, rfl⟩
  have hn : n ≤ 67 := en ▸ side_len hE.call.inputs.bounded hl
  obtain ⟨hr, hm⟩ := h.range
  rw [← en] at hr
  have hrm : 1 ≤ rm n 16 ∧ rm n 16 ≤ 16 ∧ (n - rm n 16) % 16 = 0 := by unfold rm; split <;> omega
  have hsn := blk_seen hE hb (by omega) hl (o := 40 * i) (n := 640) (by decide) (by omega)
  let κ : Nat → Nat := fun j ↦ (blkAt c.a l (i + j)).kappa
  have hκ : ∀ j < 16, κ j ≤ 30 := fun j hj ↦ kappa_le hE.call.inputs.bounded hl (by omega)
  let z : Nat → BitVec 512 := fun a ↦ st.data.zmms.get512 (accR a)
  obtain ⟨vs, evs⟩ : ∃ vs, vs = [off (sidePtr c l) (40 * i), BitVec.ofNat 64 n, BitVec.ofNat 64 (rm n 16), BitVec.ofNat 64 (n - i), BitVec.ofNat 64 (n - rm n 16), sidePtr c l] ++ ((List.range 16).map (fun j ↦ BitVec.ofNat 64 (κ j)) ++ (List.range 16).map fun j ↦ lane64 (z (j / 4)) (j % 4)) := ⟨_, rfl⟩
  have gk : ∀ j < 16, pG c.m0 vs (24 + j) = BitVec.ofNat 64 (κ j) := fun j hj ↦ by
    rw [evs, pG_app (i := 24) rfl, List.getD_append _ _ _ _ (by simpa using hj), getD_range hj]
  have gz : ∀ a < 4, ∀ j < 4, pG c.m0 vs (40 + 4 * a + j) = lane64 (z a) j := fun a ha j hj ↦ by
    rw [show 40 + 4 * a + j = 24 + (16 + (4 * a + j)) by omega, evs, pG_app (i := 24) rfl, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left, getD_range (by omega), show (4 * a + j) / 4 = a by omega, show (4 * a + j) % 4 = j by omega]
  have W : Walk k c _ _ _ _ sdB _ _ := walkC (i := 955) (ret := 0) (rsN := [(18, 640)]) (vs := vs) (regs := [(.rax, .var 19), (.rsi, .ptr 1 624), (.rdx, .var 20), (.r8, .var 21), (.rcx, .var 22), (.rbx, .var 23)])
    (words := (List.range 16).map (fun j ↦ ⟨1, 24 + 40 * j, 8, .var (24 + j)⟩) ++ wds 0 680 4 (fun _ ↦ .lit 1)) (al := []) (os := []) (ls := []) (vr := [(.mm0, lanes 40), (.mm1, lanes 44), (.mm2, lanes 48), (.mm3, lanes 52), (.mm10, msk4), (.mm11, ones4)])
    hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; rw [evs]; exact .inr hsn.seen) (List.pairwise_singleton _ _) (by subst evs en; exact ⟨rv h.at_.rax, h.rsi.trans (by rw [← off_add]; rfl), rv h.rdx, rv h.r8, rv h.rcx, rv h.at_.rbx, trivial⟩)
    (wordsAt_all fun w hw ↦ (List.mem_append.mp hw).elim (fun hw ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have hj := List.mem_range.mp hj
        refine ⟨rfl, by simp only; omega, (by decide : 1 ≤ 1), ?_⟩
        rw [var_eval, env_vars, gk j hj]
        have := kap_word hE hb hl (i := i) (j := j) (by omega)
        subst evs
        exact this)
      (wordsAt_wds (o := 672) (m := st.data) rfl (fun j hj ↦ by rw [lit_eval]; exact wn (h.at_.at_.blt.glob.w1 j hj)) w))
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact vecOk_lanes h.lan.1 (gz 0 (by decide))
      · exact vecOk_lanes h.lan.2.1 (gz 1 (by decide))
      · exact vecOk_lanes h.lan.2.2.1 (gz 2 (by decide))
      · exact vecOk_lanes h.lan.2.2.2 (gz 3 (by decide))
      · exact lits_ok.mp h.mask.1
      · exact lits_ok.mp h.mask.2)
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval (sdB.envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v19 := v (j := 19) (x := BitVec.ofNat 64 n) (by rw [evs]; rfl)
  have v20 := v (j := 20) (x := BitVec.ofNat 64 (rm n 16)) (by rw [evs]; rfl)
  have v21 := v (j := 21) (x := BitVec.ofNat 64 (n - i)) (by rw [evs]; rfl)
  have v22 := v (j := 22) (x := BitVec.ofNat 64 (n - rm n 16)) (by rw [evs]; rfl)
  have v23 := v (j := 23) (x := sidePtr c l) (by rw [evs]; rfl)
  -- the lanes after the round
  have ln : ∀ a < 4, ∀ j < 4, (lnB a j).eval (sdB.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (2 ^ κ (4 * a + j)) + lane64 (z a) j := fun a ha j hj ↦ by
    rw [lnB, plus_eval, pwB_eval (n := κ (4 * a + j)) (by rw [env_vars, ← gk _ (by omega), Nat.add_assoc]) (hκ _ (by omega)), var_eval, env_vars, gz a ha j hj]
  have e16 : BitVec.ofNat 64 (sumK c.a l (i + 16)) = BitVec.ofNat 64 (sumK c.a l i) + (BitVec.ofNat 64 (2 ^ κ 0) + BitVec.ofNat 64 (2 ^ κ 1) + BitVec.ofNat 64 (2 ^ κ 2) + BitVec.ofNat 64 (2 ^ κ 3) + BitVec.ofNat 64 (2 ^ κ 4) + BitVec.ofNat 64 (2 ^ κ 5) + BitVec.ofNat 64 (2 ^ κ 6) + BitVec.ofNat 64 (2 ^ κ 7) +
      BitVec.ofNat 64 (2 ^ κ 8) + BitVec.ofNat 64 (2 ^ κ 9) + BitVec.ofNat 64 (2 ^ κ 10) + BitVec.ofNat 64 (2 ^ κ 11) + BitVec.ofNat 64 (2 ^ κ 12) + BitVec.ofNat 64 (2 ^ κ 13) + BitVec.ofNat 64 (2 ^ κ 14) + BitVec.ofNat 64 (2 ^ κ 15)) := by
    simp only [← BitVec.ofNat_add]
    congr 1
    simp only [sumK, κ, Nat.add_zero]
    omega
  have hsum := h.sum
  have tot : ((lnB 0 0).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 0 1).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 0 2).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 0 3).eval (sdB.envAt k (pG c.m0 vs) st.data)) +
      ((lnB 1 0).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 1 1).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 1 2).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 1 3).eval (sdB.envAt k (pG c.m0 vs) st.data)) +
      ((lnB 2 0).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 2 1).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 2 2).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 2 3).eval (sdB.envAt k (pG c.m0 vs) st.data)) +
      ((lnB 3 0).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 3 1).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 3 2).eval (sdB.envAt k (pG c.m0 vs) st.data) + (lnB 3 3).eval (sdB.envAt k (pG c.m0 vs) st.data)) = BitVec.ofNat 64 (sumK c.a l (i + 16)) := by
    rw [e16, ← hsum]
    simp only [ln, show (0 : Nat) < 4 from by decide, show (1 : Nat) < 4 from by decide, show (2 : Nat) < 4 from by decide, show (3 : Nat) < 4 from by decide, lsum, z, accR, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]
    ac_rfl
  have er8 : r8B.eval (sdB.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (n - i - 16) := by
    rw [r8B, plus_eval, lit_eval, v21]
    exact ofNat_neg (q := 16) (by omega) (by decide)
  refine W.go sdB_walk hs fun lf st2 hlf hll hs2 ↦ ?_
  have kp : ∀ t, atStill t [] sdKs lf = true → regIs lf .rax (.var 19) = true → regIs lf .rbx (.var 23) = true → st2.pc = Host.addrOf (k + t) ∧ SumAt c F s sp lines cols buf T l st2.data := fun t h1 h2 h3 ↦ by
    simp only [atStill, Bool.and_eq_true] at h1
    obtain ⟨b2, t2, r2⟩ := W.still hll h1.2 (by decide)
    exact ⟨at_pc hll (beq_iff_eq.mp h1.1), h.at_.walked C b2 t2 r2 ((regIs_eval hll h2).trans (v19.trans (by rw [en]; exact h.at_.rax.symm))) ((regIs_eval hll h3).trans (v23.trans h.at_.rbx.symm))⟩
  have vl : ∀ r ns, vIs lf r (ns.map Sym.lit) = true → Lits ns (st2.data.zmms.get512 r) := fun r q h ↦ lits_ok.mpr (hll.1.vregs _ _ (beq_iff_eq.mp h))
  have vf : ∀ r f, vIs lf r (lst4 f) = true → _ := fun r f h ↦ lan4_of (hll.1.vregs _ _ (beq_iff_eq.mp h))
  have tot' : (add4 colB).eval (sdB.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (sumK c.a l (i + 16)) := by
    rw [add4_eval, ← tot]
    simp only [colB, plus_eval]
    ac_rfl
  have ex : ∀ b, has sdBC b lf = true → decide (rm n 16 ≠ n - i - 16) = b := fun b h ↦ ne_word (by omega) (by omega) v20 er8 (has_eval h hll.2.1)
  simp only [sdBLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with (⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, m0⟩, m1⟩, m2⟩, m3⟩, m10⟩, m11⟩ | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩) | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, m0⟩, m4⟩, m5⟩
  · obtain ⟨p, q⟩ := kp _ h1 h3 h4
    have hne := of_decide_eq_true (ex _ h2)
    obtain ⟨z0, y0⟩ := vf _ _ m0
    obtain ⟨z1, y1⟩ := vf _ _ m1
    obtain ⟨z2, y2⟩ := vf _ _ m2
    obtain ⟨z3, y3⟩ := vf _ _ m3
    refine b st2 ⟨q, by rw [← en]; omega, ?_, by rw [← en]; exact (regIs_eval hll h6).trans v20, by rw [← en, show n - (i + 16) = n - i - 16 by omega]; exact (regIs_eval hll h8).trans er8, by rw [← en]; exact (regIs_eval hll h5).trans v22, ⟨z0, z1, z2, z3⟩, ?_, vl _ [63, 63, 63, 63] m10, vl _ [1, 1, 1, 1] m11⟩ p hs2
    · rw [regIs_eval hll h7]
      refine (W.ptr (i := 0) (o := 1264)).trans ?_
      subst evs
      show off (off (sidePtr c l) (40 * i)) 1264 = _
      rw [off_add]
      congr 1
    · rw [y0, y1, y2, y3]; exact tot
  · obtain ⟨p, q⟩ := kp _ h1 h3 h4
    have hne : rm n 16 = n - i - 16 := not_not.mp (of_decide_eq_false (ex _ h2))
    refine d st2 ⟨q, by rw [← en]; omega, ?_, ?_, (regIs_eval hll h7).trans tot'⟩ p hs2
    · rw [regIs_eval hll h5, plus_eval, lit_eval, at40_eval v23 v22, show n - rm n 16 = i + 16 by omega]
      rw [BitVec.add_comm, ← off, off_add]
    · rw [← en, regIs_eval hll h6, minus_eval v19 v22 (by omega)]
      congr 1
      omega
  · obtain ⟨p, q⟩ := kp _ h1 h3 h4
    have hne : rm n 16 = n - i - 16 := not_not.mp (of_decide_eq_false (ex _ h2))
    have h5' : 5 ≤ rm n 16 := by
      have := has_eval h2' hll.2.1
      simp only [SBool.eval, v20, lit_eval] at this
      obtain ⟨q, hq⟩ : ∃ q : Fin 17, rm n 16 = q := ⟨⟨rm n 16, by omega⟩, rfl⟩
      rw [hq] at this ⊢
      clear hq
      revert q
      decide +kernel
    have er := remS_eval (m := 3) (.inr rfl) v19 (by omega)
    have hr4 : 1 ≤ rm n 4 ∧ rm n 4 ≤ 4 ∧ (n - rm n 4) % 4 = 0 := by unfold rm; split <;> omega
    obtain ⟨z0, y0⟩ := lan1_of (hll.1.vregs _ _ (beq_iff_eq.mp m0))
    refine e st2 ⟨q, by rw [← en]; omega, ?_, ?_, by rw [← en]; exact (regIs_eval hll h5).trans (minus_eval v19 er (by omega)), z0, by rw [y0]; exact tot', vl _ [63, 63, 63, 63] m4, vl _ [1, 1, 1, 1] m5⟩ p hs2
    · rw [regIs_eval hll h7, plus_eval, lit_eval, at40_eval v23 v22, show n - rm n 16 = i + 16 by omega]
      rw [BitVec.add_comm, ← off, off_add]
    · rw [← en, regIs_eval hll h6]
      have e1 := plus_eval (a := .var 22) (b := remS (.var 19) 3) (env := sdB.envAt k (pG c.m0 vs) st.data)
      rw [v22, er, ← BitVec.ofNat_add, show n - rm n 16 + rm n (3 + 1) = i + 16 + rm n 4 by rw [show 3 + 1 = 4 from rfl]; omega] at e1
      simp only [minus, Sym.eval] at e1 v19 ⊢
      rw [e1, v19, ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_eq]

/-- **A round of the loop over four blocks.** -/
theorem sumC_step (C : BltLib k Sr c s0) (hl : l < 3) (h : SumC c F s sp lines cols buf T l i st.data) (hpc : st.pc = Host.addrOf (k + 1026)) (hs : Reaches s0 st)
    (e : ∀ st2, SumC c F s sp lines cols buf T l (i + 4) st2.data → st2.pc = Host.addrOf (k + 1026) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (d : ∀ st2, SumD c F s sp lines cols buf T l (i + 4) st2.data → st2.pc = Host.addrOf (k + 1052) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.at_.at_.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l 0).length []) 0 st.data := hB.body
  obtain ⟨n, en⟩ : ∃ n, n = (sideBlks c.a l).length := ⟨_, rfl⟩
  have hn : n ≤ 67 := en ▸ side_len hE.call.inputs.bounded hl
  obtain ⟨hr, hm⟩ := h.range
  rw [← en] at hr
  have hrm : 1 ≤ rm n 4 ∧ rm n 4 ≤ 4 ∧ (n - rm n 4) % 4 = 0 := by unfold rm; split <;> omega
  have hsn := blk_seen hE hb (by omega) hl (o := 40 * i) (n := 160) (by decide) (by omega)
  let κ : Nat → Nat := fun j ↦ (blkAt c.a l (i + j)).kappa
  have hκ : ∀ j < 4, κ j ≤ 30 := fun j hj ↦ kappa_le hE.call.inputs.bounded hl (by omega)
  let z : BitVec 512 := st.data.zmms.get512 .mm0
  obtain ⟨vs, evs⟩ : ∃ vs, vs = [off (sidePtr c l) (40 * i), BitVec.ofNat 64 n, BitVec.ofNat 64 (i + rm n 4) - BitVec.ofNat 64 n, 0, BitVec.ofNat 64 (n - rm n 4), sidePtr c l] ++ ((List.range 16).map (fun j ↦ BitVec.ofNat 64 (κ j)) ++ (List.range 4).map fun j ↦ lane64 z j) := ⟨_, rfl⟩
  have gk : ∀ j < 16, pG c.m0 vs (24 + j) = BitVec.ofNat 64 (κ j) := fun j hj ↦ by
    rw [evs, pG_app (i := 24) rfl, List.getD_append _ _ _ _ (by simpa using hj), getD_range hj]
  have gz : ∀ j < 4, pG c.m0 vs (40 + j) = lane64 z j := fun j hj ↦ by
    rw [show 40 + j = 24 + (16 + j) by omega, evs, pG_app (i := 24) rfl, List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left, getD_range hj]
  have W : Walk k c _ _ _ _ sdC _ _ := walkC (i := 1026) (ret := 0) (rsN := [(18, 160)]) (vs := vs) (regs := [(.rax, .var 19), (.rsi, .ptr 1 144), (.rdx, .var 20), (.rcx, .var 22), (.rbx, .var 23)])
    (words := (List.range 4).map fun j ↦ ⟨1, 24 + 40 * j, 8, .var (24 + j)⟩) (al := []) (os := []) (ls := []) (vr := [(.mm0, lanes 40), (.mm4, msk4), (.mm5, ones4)])
    hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; rw [evs]; exact .inr hsn.seen) (List.pairwise_singleton _ _) (by subst evs en; exact ⟨rv h.at_.rax, h.rsi.trans (by rw [← off_add]; rfl), rv h.rdx, rv h.rcx, rv h.at_.rbx, trivial⟩)
    (wordsAt_all fun w hw ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have hj := List.mem_range.mp hj
        refine ⟨rfl, by simp only; omega, (by decide : 1 ≤ 1), ?_⟩
        rw [var_eval, env_vars, gk j (by omega)]
        have := kap_word hE hb hl (i := i) (j := j) (by omega)
        subst evs
        exact this)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact vecOk_lanes h.lan gz
      · exact lits_ok.mp h.mask.1
      · exact lits_ok.mp h.mask.2)
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval (sdC.envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v19 := v (j := 19) (x := BitVec.ofNat 64 n) (by rw [evs]; rfl)
  have v20 := v (j := 20) (x := BitVec.ofNat 64 (i + rm n 4) - BitVec.ofNat 64 n) (by rw [evs]; rfl)
  have v22 := v (j := 22) (x := BitVec.ofNat 64 (n - rm n 4)) (by rw [evs]; rfl)
  have v23 := v (j := 23) (x := sidePtr c l) (by rw [evs]; rfl)
  have ln : ∀ j < 4, (lnC j).eval (sdC.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (2 ^ κ j) + lane64 z j := fun j hj ↦ by
    rw [lnC, plus_eval, pwC_eval (n := κ j) (by rw [env_vars, ← gk _ (by omega)]) (hκ _ (by omega)), var_eval, env_vars, gz j hj]
  have e4 : BitVec.ofNat 64 (sumK c.a l (i + 4)) = BitVec.ofNat 64 (sumK c.a l i) + (BitVec.ofNat 64 (2 ^ κ 0) + BitVec.ofNat 64 (2 ^ κ 1) + BitVec.ofNat 64 (2 ^ κ 2) + BitVec.ofNat 64 (2 ^ κ 3)) := by
    simp only [← BitVec.ofNat_add]
    congr 1
    simp only [sumK, κ, Nat.add_zero]
    omega
  have hsum := h.sum
  have tot : (lnC 0).eval (sdC.envAt k (pG c.m0 vs) st.data) + (lnC 1).eval (sdC.envAt k (pG c.m0 vs) st.data) + (lnC 2).eval (sdC.envAt k (pG c.m0 vs) st.data) + (lnC 3).eval (sdC.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (sumK c.a l (i + 4)) := by
    rw [e4, ← hsum]
    simp only [ln, show (0 : Nat) < 4 from by decide, show (1 : Nat) < 4 from by decide, show (2 : Nat) < 4 from by decide, show (3 : Nat) < 4 from by decide, lsum, z]
    ac_rfl
  have ed : (plus (.lit 4) (.var 20)).eval (sdC.envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (i + 4 + rm n 4) - BitVec.ofNat 64 n := by
    rw [plus_eval, lit_eval, v20, show i + 4 + rm n 4 = 4 + (i + rm n 4) by omega, BitVec.ofNat_add 4]
    generalize BitVec.ofNat 64 (i + rm n 4) = x
    generalize BitVec.ofNat 64 n = y
    bv_omega
  refine W.go sdC_walk hs fun lf st2 hlf hll hs2 ↦ ?_
  have kp : ∀ t, atStill t [] sdKs lf = true → regIs lf .rax (.var 19) = true → regIs lf .rbx (.var 23) = true → st2.pc = Host.addrOf (k + t) ∧ SumAt c F s sp lines cols buf T l st2.data := fun t h1 h2 h3 ↦ by
    simp only [atStill, Bool.and_eq_true] at h1
    obtain ⟨b2, t2, r2⟩ := W.still hll h1.2 (by decide)
    exact ⟨at_pc hll (beq_iff_eq.mp h1.1), h.at_.walked C b2 t2 r2 ((regIs_eval hll h2).trans (v19.trans (by rw [en]; exact h.at_.rax.symm))) ((regIs_eval hll h3).trans (v23.trans h.at_.rbx.symm))⟩
  have vl : ∀ r ns, vIs lf r (ns.map Sym.lit) = true → Lits ns (st2.data.zmms.get512 r) := fun r q h ↦ lits_ok.mpr (hll.1.vregs _ _ (beq_iff_eq.mp h))
  have eq0 : BitVec.ofNat 64 (i + 4 + rm n 4) - BitVec.ofNat 64 n = BitVec.ofNat 64 0 ↔ i + 4 + rm n 4 = n := ⟨fun h ↦ by
    have := congrArg BitVec.toNat (BitVec.sub_eq_iff_eq_add.mp h)
    rw [← BitVec.ofNat_add, nat64 (by omega), nat64 (by omega)] at this
    omega, fun h ↦ by rw [h]; exact BitVec.sub_self _⟩
  simp only [sdCLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, m0⟩, m4⟩, m5⟩ | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  · obtain ⟨p, q⟩ := kp _ h1 h3 h4
    have hne := ne_true (has_eval h2 hll.2.1)
    rw [ed, lit_eval] at hne
    have hne : ¬ i + 4 + rm n 4 = n := fun h ↦ hne (eq0.mpr h)
    obtain ⟨z0, y0⟩ := lan4_of (hll.1.vregs _ _ (beq_iff_eq.mp m0))
    refine e st2 ⟨q, by rw [← en]; omega, ?_, by rw [← en]; exact (regIs_eval hll h6).trans ed, by rw [← en]; exact (regIs_eval hll h5).trans v22, z0, y0.trans tot, vl _ [63, 63, 63, 63] m4, vl _ [1, 1, 1, 1] m5⟩ p hs2
    rw [regIs_eval hll h7]
    refine (W.ptr (i := 0) (o := 304)).trans ?_
    subst evs
    show off (off (sidePtr c l) (40 * i)) 304 = _
    rw [off_add]
    congr 1
  · obtain ⟨p, q⟩ := kp _ h1 h3 h4
    have hne := ne_false (has_eval h2 hll.2.1)
    rw [ed, lit_eval] at hne
    have hne := eq0.mp hne
    refine d st2 ⟨q, by rw [← en]; omega, ?_, ?_, (regIs_eval hll h7).trans (add4_eval.trans tot)⟩ p hs2
    · rw [regIs_eval hll h5, plus_eval, lit_eval, at40_eval v23 v22, show n - rm n 4 = i + 4 by omega]
      rw [BitVec.add_comm, ← off, off_add]
    · rw [← en, regIs_eval hll h6, minus_eval v19 v22 (by omega)]
      congr 1
      omega

/-- **A round of the loop over one block**; after the last block the side's number of leaves is stored, and the head of its first block is next. -/
theorem sumD_step (C : BltLib k Sr c s0) (hl : l < 3) (h : SumD c F s sp lines cols buf T l i st.data) (hpc : st.pc = Host.addrOf (k + 1052)) (hs : Reaches s0 st)
    (d : ∀ st2, SumD c F s sp lines cols buf T l (i + 1) st2.data → st2.pc = Host.addrOf (k + 1052) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (next : ∀ st2, BlkAt c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1065) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.at_.at_.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l 0).length []) 0 st.data := hB.body
  obtain ⟨n, en⟩ : ∃ n, n = (sideBlks c.a l).length := ⟨_, rfl⟩
  have hn : n ≤ 67 := en ▸ side_len hE.call.inputs.bounded hl
  have hr := h.range
  have hκ := kappa_le hE.call.inputs.bounded hl hr
  rw [← en] at hr
  have hsn := blk_seen hE hb (by omega) hl (o := 40 * i + 24) (n := 8) (by decide) (by omega)
  have W : Walk k c _ _ _ _ (sdD l) _ _ := walkC (i := 1052) (ret := 0) (rsN := [(18, 8)]) (vs := [off (sidePtr c l) (40 * i + 24), BitVec.ofNat 64 n, BitVec.ofNat 64 (n - i), BitVec.ofNat 64 (sumK c.a l i), sidePtr c l, bf c.m0 (1296 + 32 * l), BitVec.ofNat 64 (blkAt c.a l i).kappa])
    (regs := [(.rcx, .ptr 1 0), (.rax, .var 19), (.rdx, .var 20), (.rsi, .var 21), (.rbx, .var 22), (.r10, .lit 1), (.r15, .var 23), (.r14, .lit l)]) (words := [⟨1, 0, 8, .var 24⟩]) (al := []) (os := []) (ls := []) (vr := [])
    hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact .inr hsn.seen) (List.pairwise_singleton _ _)
    ⟨h.rcx.trans (BitVec.add_zero _).symm, rv (by rw [en]; exact h.at_.rax), rv (by rw [en]; exact h.rdx), rv h.rsi, rv h.at_.rbx, h.at_.at_.r10.trans lit_eval.symm, rv h.at_.r15, h.at_.at_.r14.trans lit_eval.symm, trivial⟩
    ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv (by
      have := kap_word hE hb hl (i := i) (j := 0) (by omega)
      rw [off_add] at this
      show WordAt _ (off (off (sidePtr c l) (40 * i + 24)) 0) 8 _
      rw [off_zero]
      exact this)⟩, trivial⟩
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  generalize hv : [off (sidePtr c l) (40 * i + 24), BitVec.ofNat 64 n, BitVec.ofNat 64 (n - i), BitVec.ofNat 64 (sumK c.a l i), sidePtr c l, bf c.m0 (1296 + 32 * l), BitVec.ofNat 64 (blkAt c.a l i).kappa] = vs at W
  have v : ∀ {j : Nat} {x : BitVec 64}, pG c.m0 vs j = x → (Sym.var j).eval ((sdD l).envAt k (pG c.m0 vs) st.data) = x := fun h ↦ var_eval.trans h
  have v19 := v (j := 19) (x := BitVec.ofNat 64 n) (by rw [← hv]; rfl)
  have v20 := v (j := 20) (x := BitVec.ofNat 64 (n - i)) (by rw [← hv]; rfl)
  have v21 := v (j := 21) (x := BitVec.ofNat 64 (sumK c.a l i)) (by rw [← hv]; rfl)
  have v22 := v (j := 22) (x := sidePtr c l) (by rw [← hv]; rfl)
  have v23 := v (j := 23) (x := bf c.m0 (1296 + 32 * l)) (by rw [← hv]; rfl)
  have es : (plus (pwD 24) (.var 21)).eval ((sdD l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (sumK c.a l (i + 1)) := by
    rw [plus_eval, pwD_eval (n := (blkAt c.a l i).kappa) (by rw [← hv]; rfl) hκ, v21, ← BitVec.ofNat_add, Nat.add_comm]
    rfl
  have ed : (minus (.var 20) (.lit 1)).eval ((sdD l).envAt k (pG c.m0 vs) st.data) = BitVec.ofNat 64 (n - (i + 1)) := by
    rw [minus_eval v20 lit_eval (by omega)]
    congr 1
  refine W.go (sdD_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  simp only [sdDLf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, w64⟩, w232⟩, wl⟩
  · simp only [atStill, Bool.and_eq_true] at h1
    obtain ⟨b2, t2, r2⟩ := W.still hll h1.2 (by decide)
    have hne := of_decide_eq_true (ne_word (by omega) (by decide) ed lit_eval (has_eval h2 hll.2.1))
    have hx := (regIs_eval hll h4).trans v19
    refine d st2 ⟨h.at_.walked C b2 t2 (fun r hr ↦ ?_) (hx.trans (by rw [en]; exact h.at_.rax.symm)) ((regIs_eval hll h5).trans (v22.trans h.at_.rbx.symm)), by rw [← en]; omega, ?_, by rw [← en]; exact (regIs_eval hll h6).trans ed, (regIs_eval hll h7).trans es⟩ (at_pc hll (beq_iff_eq.mp h1.1)) hs2
    · simp only [sdKs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact r2 _ (by simp)
      · exact (regIs_eval hll h8).trans (lit_eval.trans h.at_.at_.r10.symm)
      · exact r2 _ (by simp)
      · exact r2 _ (by simp)
      · exact (regIs_eval hll h9).trans (lit_eval.trans h.at_.at_.r14.symm)
      · exact (regIs_eval hll h10).trans (v23.trans h.at_.r15.symm)
    · rw [regIs_eval hll h3]
      refine (W.ptr (i := 0) (o := 40)).trans ?_
      subst hv
      show off (off (sidePtr c l) (40 * i + 24)) 40 = _
      rw [off_add]
      congr 1
  · simp only [atStill, Bool.and_eq_true] at h1
    obtain ⟨b2, t2, r2⟩ := W.still hll h1.2 (by clear * - hl; revert l; decide)
    have hne : n - (i + 1) = 0 := not_not.mp (of_decide_eq_false (ne_word (by omega) (by decide) ed lit_eval (has_eval h2 hll.2.1)))
    have e1 : i + 1 = n := by omega
    have g : ∀ {o : Nat} {x : Sym} {y : BitVec 64}, frIs (sdD l) o x lf = true → x.eval ((sdD l).envAt k (pG c.m0 vs) st.data) = y → FW c st2.data o y.toNat := fun h e ↦ by
      have := W.word hll h (by omega) (Nat.zero_le _)
      rw [e] at this
      exact this
    have g1 := g wl es
    have g2 := g w232 (at40_eval v22 v19)
    rw [en] at g2
    have hlt := sumK_lt hE.call.inputs.bounded hl
    rw [e1, en, nat64 (by omega)] at g1
    refine next st2 ⟨h.at_.at_.blt.keepN hE b2 ⟨t2.fr, t2.own.sub own_nil⟩ (by clear * - hl; revert l; decide) fun j hj ↦ ?_, ⟨g w64 v23, t2.fw h.at_.w104 (by clear * - hl; revert l; decide) (by decide), g2, (t2.eqs (n := 24) (by clear * - hl; revert l; decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) h.at_.beta⟩, by rw [← en]; omega,
      (r2 _ (by simp)).trans h.at_.at_.r9, (regIs_eval hll h5).trans lit_eval, (r2 _ (by simp)).trans h.at_.at_.r11, (r2 _ (by simp)).trans h.at_.r12, (regIs_eval hll h6).trans lit_eval, (regIs_eval hll h7).trans v23, (regIs_eval hll h4).trans lit_eval, by rw [regIs_eval hll h3, v22, Nat.mul_zero, off_zero]⟩ (at_pc hll (beq_iff_eq.mp h1.1)) hs2
    by_cases e : j = l
    · rw [e, lensN, ite_eq_left (by omega), lenOf_eq _ _ hl, ite_eq_right (by omega)]
      exact g1
    · have h0 := t2.fw (h.at_.at_.blt.lens j hj) (by clear * - e hj hl; revert l j; decide) (by omega)
      have e : lensN c.a s (l + 1) j = lensN c.a s l j := by
        unfold lensN
        by_cases h : j < l
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [e]
      exact h0

/-- **The loop over one block.** -/
theorem sumD_all (C : BltLib k Sr c s0) (hl : l < 3) (next : ∀ st2, BlkAt c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1065) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    ∀ n i st, n = (sideBlks c.a l).length - i → SumD c F s sp lines cols buf T l i st.data → st.pc = Host.addrOf (k + 1052) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, _, _, e, h, _, _ => absurd h.range (by omega)
  | n + 1, _, _, e, h, hpc, hs => sumD_step C hl h hpc hs (fun st2 h2 p2 s2 ↦ sumD_all C hl next n _ st2 (by omega) h2 p2 s2) next

/-- **The loop over four blocks.** -/
theorem sumC_all (C : BltLib k Sr c s0) (hl : l < 3) (next : ∀ st2, BlkAt c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1065) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    ∀ n i st, (sideBlks c.a l).length - i ≤ n → SumC c F s sp lines cols buf T l i st.data → st.pc = Host.addrOf (k + 1026) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, _, _, e, h, _, _ => absurd h.range.1 (by omega)
  | n + 1, _, _, e, h, hpc, hs => sumC_step C hl h hpc hs (fun st2 h2 p2 s2 ↦ sumC_all C hl next n _ st2 (by omega) h2 p2 s2) fun st2 h2 p2 s2 ↦ sumD_all C hl next _ _ st2 rfl h2 p2 s2

/-- **The loop over sixteen blocks.** -/
theorem sumB_all (C : BltLib k Sr c s0) (hl : l < 3) (next : ∀ st2, BlkAt c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1065) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    ∀ n i st, (sideBlks c.a l).length - i ≤ n → SumB c F s sp lines cols buf T l i st.data → st.pc = Host.addrOf (k + 955) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, _, _, e, h, _, _ => absurd h.range.1 (by omega)
  | n + 1, _, _, e, h, hpc, hs => sumB_step C hl h hpc hs (fun st2 h2 p2 s2 ↦ sumB_all C hl next n _ st2 (by omega) h2 p2 s2) (fun st2 h2 p2 s2 ↦ sumC_all C hl next _ _ st2 (Nat.le_refl _) h2 p2 s2) fun st2 h2 p2 s2 ↦ sumD_all C hl next _ _ st2 rfl h2 p2 s2

end

#guard_axioms sumB_all

end

end ProverAsm.Bus.X64.Balance.CutState
