module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Phase
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Walk
import ProverAsm.Heavy

/-!
# One body of the embedding loop, for any position of the block (x86-64)

Body `k` of a slice group `(r, zs)` puts the 32 packs of one position `p` of the block (`embPos r zs k`) at place `x = k / 4`, slice `s = k % 4` of the box. It is walked in three parts:

- from directive 575 of the body before it to 402: the loop's jump back, the check of the block's bounds, and the two loads (`nextB`, for each `(r, zs, k)`). Only this part has the position as a number;
- 402 to 489: `avx2::embed` on eight variables, the position's words (`EmbedOk`, checked once for all bodies);
- 489 to 575: the 32 packs stored, on sixteen variables (`storeB`, for each `(x, s)`).

**`body_ok`**: from 575 of body `k` to 575 of body `k + 1`, with the packs of body `k + 1` at their variables, and with any words `W` that are apart from what these walks write.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1 ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-! ## The templates -/

/-- Four variables from `v`. -/
def v4 (v : Nat) : List Sym := [.var v, .var (v + 1), .var (v + 2), .var (v + 3)]

/-- The first position of slice group `(r, zs)`. -/
def bOf (r zs : Nat) : Nat := 320 * r + 4 * zs

/-- What the embedding and the stores read: the masks and the code's constants. -/
def maskC : List Write := maskWords ++ constWords

/-- The frame's constants in the bodies of place `x`. -/
def bodyF (r zs x : Nat) : List Write :=
  [⟨0, 8, 8, .lit (bOf r zs + 256)⟩, ⟨0, 64, 8, .lit (bOf r zs)⟩, ⟨0, 96, 8, .lit (17664 + 1024 * x)⟩, ⟨0, 128, 8, .lit (bOf r zs + 64)⟩, ⟨0, 160, 8, .lit (bOf r zs + 128)⟩,
    ⟨0, 256, 8, .lit (bOf r zs + 192)⟩, ⟨0, 288, 8, .lit (1600 - bOf r zs - 64 * x)⟩, ⟨0, 352, 8, .lit (x + 1)⟩, ⟨0, 496, 8, .lit (r + 1)⟩, ⟨0, 504, 8, .lit (320 * r)⟩,
    ⟨0, 512, 8, .lit (4 * zs + 4)⟩, ⟨0, 520, 8, .lit (15 - zs)⟩, ⟨0, 528, 8, .ptr 5 0⟩]

/-- The frame's constants above the masks. -/
def bodyG (r zs : Nat) : List Write :=
  [⟨0, 3752, 8, .ptr 1 21760⟩, ⟨0, 3768, 8, .lit 5⟩, ⟨0, 3776, 8, .lit (bOf r zs)⟩, ⟨0, 3784, 8, .lit (bOf r zs + 64)⟩, ⟨0, 3792, 8, .lit (bOf r zs + 128)⟩, ⟨0, 3800, 8, .lit (bOf r zs + 192)⟩,
    ⟨0, 3808, 8, .lit (bOf r zs + 256)⟩, ⟨0, 3816, 8, .lit 0⟩, ⟨0, 3824, 8, .lit 0⟩]

/-- **The words of a body**, in order. -/
def bodyW (r zs x : Nat) : List Write := bodyF r zs x ++ (maskWords ++ (bodyG r zs ++ constWords))

/-- The frame's and the box's bases. -/
def baseR : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.r15, .ptr 1 0)]
/-- The place's packs and the slice. -/
def slotR (x c : Nat) : List (Reg64 × Sym) := [(.r10, .ptr 1 (17632 + 1024 * (x : Int))), (.r14, .lit c)]
/-- The row's other positions, which the stores load again from the frame. -/
def rowR (r zs : Nat) : List (Reg64 × Sym) := [(.r8, .lit (bOf r zs + 192)), (.r9, .lit (bOf r zs + 128)), (.r11, .lit (bOf r zs + 64))]
/-- The block's offset and the row's other positions. -/
def restR (r zs p : Nat) : List (Reg64 × Sym) := (.rdi, .lit (8 * p)) :: rowR r zs

/-- **The template of a body** at place `x`, count `c`, position `p`. -/
def bodyT (r zs x c p : Nat) : CutT := ⟨baseR ++ (slotR x c ++ restR r zs p), bodyW r zs x, []⟩

/-- The jumps of the staging, without `run_group`'s. -/
def jtB : List (Nat × Nat) :=
  [(396, 2244), (398, 2250), (577, 394), (582, 381), (586, 2278), (590, 2268), (594, 2281), (596, 2268), (600, 2288), (602, 2268), (605, 2294), (607, 2268), (610, 2297),
    (612, 2268), (615, 2304), (617, 2268), (620, 2310), (622, 2268), (625, 2313), (627, 2268), (630, 2320), (632, 2268), (635, 2326), (637, 2268), (640, 2335), (642, 2268),
    (645, 2342), (647, 2268), (650, 2328), (652, 2268), (655, 2348), (657, 2268), (660, 2330), (662, 2268), (2017, 701), (2024, 351), (2027, 343)]

/-! ## The checks -/

/-- What the way to the next body writes. -/
def wrN : List (Nat × Nat × Nat) := [(0, 96, 8), (0, 288, 8), (0, 352, 8)]

/-- What the stores write: five words of the frame, and the packs. -/
def wrS (x s : Nat) : List (Nat × Nat × Nat) :=
  [(0, 32, 8), (0, 192, 8), (0, 320, 8), (0, 384, 8), (0, 416, 8)] ++ (List.range 32).map fun q ↦ (1, packOff x q s, 8)

/-- The two vectors hold position `p` of the block. -/
def loadB (p : Nat) (S : SState) : Bool := S.vreg .mm1 == some (blockLanes p false) && S.vreg .mm0 == some (blockLanes p true)

/-- **From body `k` to the loads of body `k + 1`.** -/
def nextB (r zs k : Nat) : Bool :=
  walkB jtB [402] (bodyT r zs (k / 4) (k % 4 + 1) (embPos r zs k)) 575 (bodyT r zs ((k + 1) / 4) ((k + 1) % 4) (embPos r zs (k + 1))) 402 wrN [] (loadB (embPos r zs (k + 1)))

/-- The embedding's template: the position's words are variables. -/
def embedT : CutT := ⟨baseR, maskC, [(.mm1, v4 30010), (.mm0, v4 30014)]⟩

/-- **The embedding**, without its values. -/
def embedB : Bool := walkB jtB [489] embedT 402 ⟨baseR, [], []⟩ 489 [] [.rdi, .r8, .r9, .r10, .r11, .r14] fun _ ↦ true

/-- The embedding's vector in `r` at its leaf. -/
def embedV (r : RegMm) : Option (List Sym) :=
  match run code jtB [489] 402 (slay.S embedT) with
  | some [lf] => lf.S.vreg r
  | _ => none

/-- **The embedding's values**: the four vectors are `avx2::embed`'s on the variables. -/
def EmbedOk : Prop :=
  embedB = true ∧ embedV .mm3 = some (embHalfS (v4 30010)).1 ∧ embedV .mm2 = some (embHalfS (v4 30010)).2 ∧
    embedV .mm1 = some (embHalfS (v4 30014)).1 ∧ embedV .mm0 = some (embHalfS (v4 30014)).2

/-- The stores' template: the four vectors are variables. -/
def storeT (x s : Nat) : CutT := ⟨baseR ++ slotR x s, maskC, [(.mm3, v4 30020), (.mm2, v4 30024), (.mm1, v4 30028), (.mm0, v4 30032)]⟩

/-- **The stores** at place `x`, slice `s`. R8, R9 and R11 are loaded again from the frame. -/
def storeB (x s : Nat) : Bool :=
  walkB jtB [575] (storeT x s) 489 ⟨baseR ++ slotR x (s + 1), [], []⟩ 575 (wrS x s) [.rdi] fun S ↦
    S.reg .r8 == some (.load 0 256 8) && S.reg .r9 == some (.load 0 160 8) && S.reg .r11 == some (.load 0 128 8) &&
    (List.range 32).all fun q ↦ loadSym (S.mem ++ S.known) 1 (packOff x q s) 8 == packH (v4 30020, v4 30024) (v4 30028, v4 30032) q

/-! ## The values between the walks -/

/-- The four vectors of `avx2::embed` on `w`. -/
def emb4 (w : ℕ → BitVec 64) : ℕ → BitVec 256
  | 0 => (embedHalf w 0).1
  | 1 => (embedHalf w 0).2
  | 2 => (embedHalf w 1).1
  | _ => (embedHalf w 1).2

/-- The variables in a body with the position's words `w`. -/
def bodyV (V : ℕ → BitVec 64) (w : ℕ → BitVec 64) (i : ℕ) : BitVec 64 :=
  if i < 30000 then V i else if i < 30020 then w (i - 30010) else lane64 (emb4 w ((i - 30020) / 4)) ((i - 30020) % 4)

end

public section

section
variable [Kraken.Labels] {V : ℕ → BitVec 64} {m : MachineData} {T : CutT}

/-- The registers of a template, each named once. -/
theorem AtCut.regs_all (h : AtCut slay T V m) (hn : ∀ p ∈ T.regs, T.regs.lookup p.1 = some p.2) : ∀ p ∈ T.regs, m.regs.get64 p.1 = p.2.eval (slay.env m V) :=
  fun p hp ↦ h.reg (hn p hp)

theorem vlaneAt_v4 {env : Env} {v j : ℕ} (hj : j < 4) : (vlaneAt (v4 v) j).eval env = env.vars (v + j) := by
  interval_cases j <;> rfl

omit [Kraken.Labels] in
theorem vlaneAt_high {ls : List Sym} (h : ls.length = 4) {j : ℕ} (hj : 4 ≤ j) : vlaneAt ls j = .lit 0 := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- Four lanes that are variables. -/
theorem vecOk_v4 {e1 e2 : Env} {ls : List Sym} (hl : ls.length = 4) {n v : ℕ} {x : BitVec n} (h : VecOk e1 ls x) (hv : ∀ j < 4, e2.vars (v + j) = (vlaneAt ls j).eval e1) :
    VecOk e2 (v4 v) x := fun j hj ↦ by
  rcases Nat.lt_or_ge j 4 with h4 | h4
  · rw [vlaneAt_v4 h4, hv j h4]
    exact h j hj
  · rw [vlaneAt_high rfl h4]
    have := h j hj
    rwa [vlaneAt_high hl h4] at this

omit [Kraken.Labels] in
theorem embHalfS_length (v : ℕ) : (embHalfS (v4 v)).1.length = 4 ∧ (embHalfS (v4 v)).2.length = 4 := ⟨rfl, rfl⟩

omit [Kraken.Labels] in
theorem bodyV_low (w : ℕ → BitVec 64) : ∀ i < 30000, bodyV V w i = V i := fun i hi ↦ by rw [bodyV, ite_eq_left_of_eq_true _ _ (eq_true hi)]

omit [Kraken.Labels] in
theorem bodyV_word (w : ℕ → BitVec 64) {t : ℕ} (ht : t < 10) : bodyV V w (30010 + t) = w t := by
  rw [bodyV, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel_left]

omit [Kraken.Labels] in
theorem bodyV_vec (w : ℕ → BitVec 64) {i j : ℕ} (hj : j < 4) : bodyV V w (30020 + 4 * i + j) = lane64 (emb4 w i) j := by
  rw [bodyV, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show (30020 + 4 * i + j - 30020) / 4 = i by omega,
    show (30020 + 4 * i + j - 30020) % 4 = j by omega]

/-- The position's words as the variables, and `avx2::embed` on them. -/
theorem vecOk_words {env : Env} {w : ℕ → BitVec 64} (hv : env.vars = bodyV V w) {p : ℕ} (hp : p + 4 ≤ 10) : VecOk env (v4 (30010 + p)) (load4 w p) := fun j hj ↦ by
  have hj4 : j < 4 := by omega
  rw [vlaneAt_v4 hj4, hv, Nat.add_assoc, bodyV_word w (by omega), lane64_eq_lane, load4, ProverAsm.Lanes.lane_ofLanes .W256 .W64 _ _ j (by simpa using hj4)]

theorem embed_lanes {env : Env} {w : ℕ → BitVec 64} (hv : env.vars = bodyV V w) :
    VecOk env (embHalfS (v4 30010)).1 (emb4 w 0) ∧ VecOk env (embHalfS (v4 30010)).2 (emb4 w 1) ∧ VecOk env (embHalfS (v4 30014)).1 (emb4 w 2) ∧ VecOk env (embHalfS (v4 30014)).2 (emb4 w 3) := by
  have h0 := vecOk_embHalf (half := 0) (vecOk_words hv (p := 0) (by omega))
  have h1 := vecOk_embHalf (half := 1) (vecOk_words hv (p := 4) (by omega))
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩

theorem vecOk_vec {env : Env} {w : ℕ → BitVec 64} (hv : env.vars = bodyV V w) (i : ℕ) : VecOk env (v4 (30020 + 4 * i)) (emb4 w i) := fun j hj ↦ by
  rw [vlaneAt_v4 (by omega), hv, bodyV_vec w (by omega)]

end

/-! ## The words of a body are carried -/

/-- The stores' words of the frame. -/
@[expose] def wrF : List (Nat × Nat × Nat) := [(0, 32, 8), (0, 192, 8), (0, 320, 8), (0, 384, 8), (0, 416, 8)]

/-- A word that is not in the box is apart from the packs. -/
theorem carry_wrS {x s : ℕ} {w : Write} (h : carryB wrF w = true) (h1 : w.r ≠ 1) : carryB (wrS x s) w = true := by
  simp only [carryB, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  show ((wrF ++ (List.range 32).map fun q ↦ (1, packOff x q s, 8)).all _) = true
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨h.2, List.all_eq_true.mpr fun t ht ↦ ?_⟩
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht
  simp [Ne.symm h1]

theorem carry_nil {wr : List (ℕ × ℕ × ℕ)} {w : Write} (h : carryB wr w = true) : carryB [] w = true := by
  simp only [carryB, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, rfl⟩

theorem maskC_ok : maskC.all (fun w ↦ lowB w.v && carryB wrF w && w.r != 1) = true := by decide +kernel

/-- What a walk carries is a matter of the place, for a word with a closed value. -/
theorem carryB_key {wr : List (ℕ × ℕ × ℕ)} {r o n : ℕ} {v : Sym} (hv : lowB v = true) (h : carryB wr ⟨r, o, n, .lit 0⟩ = true) : carryB wr ⟨r, o, n, v⟩ = true := by
  simp only [carryB, Bool.and_eq_true] at h ⊢
  exact ⟨⟨lowB_closed _ hv, h.1.2⟩, h.2⟩

theorem bodyFG_ok {r zs x : ℕ} {w : Write} (hw : w ∈ bodyF r zs x ++ bodyG r zs) : lowB w.v = true ∧ carryB wrF w = true ∧ w.r ≠ 1 := by
  simp only [bodyF, bodyG, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, carryB_key rfl (by decide +kernel), by simp⟩

theorem bodyW_ok {r zs x : ℕ} : ∀ w ∈ bodyW r zs x, lowB w.v = true ∧ carryB wrF w = true ∧ w.r ≠ 1 := fun w hw ↦ by
  have hm : ∀ w ∈ maskC, lowB w.v = true ∧ carryB wrF w = true ∧ w.r ≠ 1 := fun w hw ↦ by
    have h := List.all_eq_true.mp maskC_ok w hw
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  simp only [bodyW, List.mem_append] at hw
  rcases hw with h | h | h | h
  · exact bodyFG_ok (r := r) (zs := zs) (x := x) (List.mem_append_left _ h)
  · exact hm w (List.mem_append_left _ h)
  · exact bodyFG_ok (r := r) (zs := zs) (x := x) (List.mem_append_right _ h)
  · exact hm w (List.mem_append_right _ h)

theorem maskC_sub {r zs x : ℕ} : ∀ w ∈ maskC, w ∈ bodyW r zs x := fun w hw ↦ by
  rcases List.mem_append.mp hw with h | h
  · exact List.mem_append_right _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

theorem bodyT_regs (r zs x c p : ℕ) : ∀ q ∈ (bodyT r zs x c p).regs, (bodyT r zs x c p).regs.lookup q.1 = some q.2 ∧ lowB q.2 = true := fun q hq ↦ by
  simp only [bodyT, baseR, slotR, restR, rowR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ## The body -/

section
variable [Host] {C : Conf} {V : ℕ → BitVec 64} {k0 : ℕ}

theorem Keeps.setV {V V' : ℕ → BitVec 64} {m m' : MachineData} (hag : ∀ i < 30000, V' i = V i) (h : Keeps slay V' m m') : Keeps slay V m m' := by
  have e : slay.at m V' = slay.at m V := slay_at_low hag
  have e' : slay.at m' V' = slay.at m' V := slay_at_low hag
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [← e, ← e']; exact h1, fun a ha ↦ h2 a ?_, fun r b n hb ↦ h3 r b n ?_, h4⟩
  · unfold Env.Outside at ha ⊢
    rwa [Layout.env_regions, e]
  · rwa [Layout.env_regions, e]

/-- A template's words hold in the form that a walk carries. -/
theorem AtCut.bytes {T : CutT} {m : MachineData} {wr : List (ℕ × ℕ × ℕ)} (h : AtCut slay T V m) {W : List Write} (hs : ∀ w ∈ W, w ∈ T.words) (hc : ∀ w ∈ W, carryB wr w = true) :
    ∀ w ∈ W, carryB wr w = true ∧ ∀ i < w.n, m.dmem.get? ((slay.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (slay.env m V)) i) :=
  fun w hw ↦ ⟨hc w hw, fun _ hi ↦ h.word (hs w hw) hi⟩

/-- **The two loads** at the end of a walk from memory `mA`, as the position's words. -/
theorem loads_ok {block : ℕ → BitVec 64} {p : ℕ} (hp : p < 1600) {mA mB : MachineData} (hB : BlockAt V block mA) {S : SState} (hm : Match (slay.env mA V) S mB) (h : loadB p S = true) :
    ∀ q ∈ embedT.vregs, VecOk (slay.env mB (bodyV V (words block p))) q.2 (mB.zmms.get512 q.1) := by
  simp only [loadB, Bool.and_eq_true, beq_iff_eq] at h
  have hload : ∀ t < 8, (Sym.load 5 (64 * p + 8 * t) 8).eval (slay.env mA V) = words block p t := fun t ht ↦ by
    rw [Sym.eval, ProverX64V3Clmul.Pool.load_eq_wordOf, show (slay.env mA V).base 5 = V blkVar from Env.base_eq (slay_region5 mA),
      show 64 * p + 8 * t = 8 * (8 * p + t) by ring, show (slay.env mA V).mem0 = mA.dmem from rfl, (hB (8 * p + t) (by omega)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hlanes : ∀ (hi : Bool), ∀ j < 4, bodyV V (words block p) (30010 + (if hi then 4 else 0) + j) = (vlaneAt (blockLanes p hi) j).eval (slay.env mA V) := fun hi j hj ↦ by
    rw [Nat.add_assoc, bodyV_word _ (by cases hi <;> simp <;> omega), ← hload _ (by cases hi <;> simp <;> omega)]
    interval_cases j <;> cases hi <;> rfl
  intro q hq
  simp only [embedT, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact vecOk_v4 rfl (hm.vregs _ _ h.1) (hlanes false)
  · exact vecOk_v4 rfl (hm.vregs _ _ h.2) (hlanes true)

/-- **From the loads at 402 to the packs at 575**, at place `x`, slice `s`, for position `p`. `W`: any other words, apart from what the stores write. -/
theorem fill_ok (hp : Placed code k0) {r zs x s p : ℕ} (hx5 : x < 5) (hs4 : s < 4) (hemb : EmbedOk) (hstore : storeB x s = true) {block : ℕ → BitVec 64} {W : List Write}
    (hW : ∀ w ∈ W, lowB w.v = true ∧ carryB (wrS x s) w = true) (hV : ∀ q < 32, V (packVar x q s) = (embedR (words block p) q).setWidth 64)
    {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (k0 + 402)) (hA1 : AtCut slay ⟨(bodyT r zs x s p).regs ++ [], bodyW r zs x ++ W, []⟩ V st1.data)
    (hvec : ∀ q ∈ embedT.vregs, VecOk (slay.env st1.data (bodyV V (words block p))) q.2 (st1.data.zmms.get512 q.1))
    (hC : RgIn C.Rd C.Wr slay V st1.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k0 + 575) ∧
      AtCut slay ⟨(bodyT r zs x (s + 1) p).regs, bodyW r zs x ++ (embWords x s ++ W), []⟩ V st'.data ∧ Keeps slay V st1.data st'.data) st1 := by
  obtain ⟨hemb, hval⟩ := hemb
  let w := words block p
  let V' := bodyV V w
  have hlow : ∀ i < 30000, V' i = V i := bodyV_low w
  have hlowT : ∀ q ∈ (bodyT r zs x s p).regs ++ [], lowB q.2 = true := fun q hq ↦ (bodyT_regs _ _ _ _ _ q (by simpa using hq)).2
  have hlowW : ∀ u ∈ bodyW r zs x ++ W, lowB u.v = true := fun u hu ↦ (List.mem_append.mp hu).elim (fun h ↦ (bodyW_ok u h).1) fun h ↦ (hW u h).1
  have hreg1 : ∀ q ∈ (bodyT r zs x s p).regs ++ [], ((bodyT r zs x s p).regs ++ []).lookup q.1 = some q.2 := fun q hq ↦ by
    rw [List.append_nil] at hq ⊢
    exact (bodyT_regs _ _ _ _ _ q hq).1
  have hB1 : AtCut slay ⟨(bodyT r zs x s p).regs ++ [], bodyW r zs x ++ W, embedT.vregs⟩ V' st1.data :=
    AtCut.setV hA1 hlow hlowT hlowW hvec (AtCut.regs_all hA1 hreg1)
  have hR1 := AtCut.regs_all hB1 hreg1
  -- the embedding
  have hN2 : AtCut slay embedT V' st1.data := AtCut.sub hB1 (fun q hq ↦ hR1 q (List.mem_append_left _ (List.mem_append_left _ hq)))
    (fun u hu ↦ List.mem_append_left _ (maskC_sub u hu)) fun q hq ↦ hB1.2.vregs _ _ (by
      simp only [embedT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl)
  refine (carry_ok hp hemb hpc1 hN2 (RgIn.setV hC hlow) (W := bodyW r zs x ++ W) (R := slotR x s ++ restR r zs p) (AtCut.bytes hB1 (fun _ h ↦ h) fun u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ carry_nil (bodyW_ok u h).2.1) fun h ↦ carry_nil (hW u h).2) fun q hq ↦
      ⟨?_, lowB_closed _ (hlowT q (List.mem_append_left _ (List.mem_append_right _ hq))), hR1 q (List.mem_append_left _ (List.mem_append_right _ hq))⟩).bindR
    fun st2 ⟨hpc2, ⟨lf2, hrun2, _, hm2⟩, hA2, hK2⟩ ↦ ?_
  · simp only [slotR, restR, rowR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hv0, hv1, hv2, hv3⟩ := hval
  simp only [embedV, hrun2] at hv0 hv1 hv2 hv3
  obtain ⟨e0, e1, e2, e3⟩ := embed_lanes (env := slay.env st1.data V') (w := w) rfl
  have hreg2 : ∀ q ∈ baseR ++ (slotR x s ++ restR r zs p), (baseR ++ (slotR x s ++ restR r zs p)).lookup q.1 = some q.2 := fun q hq ↦ (bodyT_regs r zs x s p q hq).1
  have hlane : ∀ {ls : List Sym} {i : ℕ}, VecOk (slay.env st1.data V') ls (emb4 w i) → ∀ j < 4, (slay.env st2.data V').vars (30020 + 4 * i + j) = (vlaneAt ls j).eval (slay.env st1.data V') :=
    fun {ls i} h j hj ↦ (bodyV_vec w hj).trans (h j (by omega))
  have hB2 : AtCut slay ⟨baseR ++ (slotR x s ++ restR r zs p), [] ++ (bodyW r zs x ++ W), (storeT x s).vregs⟩ V' st2.data := by
    refine AtCut.setV hA2 (fun _ _ ↦ rfl) (fun q hq ↦ hlowT q (List.mem_append_left _ hq)) (fun u hu ↦ hlowW u hu) (fun q hq ↦ ?_) (AtCut.regs_all hA2 hreg2)
    simp only [storeT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact vecOk_v4 (embHalfS_length _).1 (hm2.vregs _ _ hv0) (hlane e0)
    · exact vecOk_v4 (embHalfS_length _).2 (hm2.vregs _ _ hv1) (hlane e1)
    · exact vecOk_v4 (embHalfS_length _).1 (hm2.vregs _ _ hv2) (hlane e2)
    · exact vecOk_v4 (embHalfS_length _).2 (hm2.vregs _ _ hv3) (hlane e3)
  have hR2 := AtCut.regs_all hB2 hreg2
  -- the stores
  have hN3 : AtCut slay (storeT x s) V' st2.data := AtCut.sub hB2 (fun q hq ↦ hR2 q (by
      rcases List.mem_append.mp hq with h | h
      exacts [List.mem_append_left _ h, List.mem_append_right _ (List.mem_append_left _ h)]))
    (fun u hu ↦ List.mem_append_right _ (List.mem_append_left _ (maskC_sub u hu))) fun q hq ↦ hB2.2.vregs _ _ (by
      simp only [storeT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl)
  refine (carry_ok hp hstore hpc2 hN3 (RgIn.keeps (RgIn.setV hC hlow) hK2) (W := bodyW r zs x ++ W) (R := [(.rdi, .lit (8 * p))]) (AtCut.bytes hB2 (fun _ h ↦ h) fun u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ carry_wrS (bodyW_ok u h).2.1 (bodyW_ok u h).2.2) fun h ↦ (hW u h).2) fun q hq ↦
      ?_).monoR fun st3 ⟨hpc3, ⟨lf3, _, hP3, hm3⟩, hA3, hK3⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨by simp, rfl, hR2 _ (List.mem_append_right _ (List.mem_append_right _ (by simp [restR])))⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hP3
  -- the packs are their variables
  have hreg3 : ∀ q ∈ (baseR ++ slotR x (s + 1)) ++ restR r zs p, ((baseR ++ slotR x (s + 1)) ++ restR r zs p).lookup q.1 = some q.2 ∧ lowB q.2 = true := fun q hq ↦ by
    rw [List.append_assoc] at hq ⊢
    exact bodyT_regs r zs x (s + 1) p q hq
  have hld : ∀ o v, (⟨0, o, 8, .lit v⟩ : Write) ∈ bodyW r zs x → (Sym.load 0 o 8).eval (slay.env st2.data V') = (Sym.lit v).eval (slay.env st3.data V') := fun o v h ↦ by
    have e := hB2.wordAt (List.mem_append_right _ (List.mem_append_left _ h))
    show (slay.env st2.data V').load 0 o 8 = BitVec.ofNat 64 v
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show (slay.env st2.data V').mem0 = st2.data.dmem from rfl, e.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hR3 : ∀ q ∈ (baseR ++ slotR x (s + 1)) ++ restR r zs p, st3.data.regs.get64 q.1 = q.2.eval (slay.env st3.data V') := fun q hq ↦ by
    have h3 := AtCut.regs_all hA3 fun q hq ↦ by
      simp only [baseR, slotR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
    rcases List.mem_append.mp hq with h | h
    · exact h3 q (List.mem_append_left _ h)
    · simp only [restR, rowR, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact h3 _ (List.mem_append_right _ (List.mem_singleton_self _))
      · exact (hm3.regs _ _ hP3.1.1.1).trans (hld 256 _ (List.mem_append_left _ (by simp [bodyF])))
      · exact (hm3.regs _ _ hP3.1.1.2).trans (hld 160 _ (List.mem_append_left _ (by simp [bodyF])))
      · exact (hm3.regs _ _ hP3.1.2).trans (hld 128 _ (List.mem_append_left _ (by simp [bodyF])))
  have hat : slay.at st3.data V' = slay.at st2.data V' := hK3.1
  have hpack : ∀ u ∈ embWords x s, ∀ i < u.n, st3.data.dmem.get? ((slay.env st3.data V').base u.r + BitVec.ofNat 64 (u.off + i)) = some (byteOf (u.v.eval (slay.env st3.data V')) i) := by
    intro u hu i hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_range] at hq
    simp only at hi ⊢
    have hR : (slay.env st2.data V').regions[1]? = some (reg st2.data .r15, 30112) := rfl
    have hbase : (slay.env st3.data V').base 1 = (slay.env st2.data V').base 1 := by simp only [Env.base, Layout.env_regions, hat]
    have hle : packOff x q s + 8 ≤ 30112 := by unfold packOff; omega
    have hmK := hm3.withKnownMemory
    rw [hbase, Env.base_eq hR, hmK.mem 1 _ 30112 hR (packOff x q s + i) (by omega), memByte_eq_ro hN3.1 hR (by omega), ← Match.byteOf_loadSym hmK hN3.1 hR hle (by decide) hi]
    refine congrArg (fun y ↦ some (byteOf y i)) ?_
    have hl := List.all_eq_true.mp hP3.2 q (List.mem_range.mpr hq)
    simp only [beq_iff_eq] at hl
    change (loadSym (lf3.S.mem ++ lf3.S.known) 1 (packOff x q s) 8).eval (slay.env st2.data V') = _
    rw [hl, packH_eval (words := w) hq (vecOk_vec rfl 0) (vecOk_vec rfl 1) (vecOk_vec rfl 2) (vecOk_vec rfl 3)]
    show _ = V' (packVar x q s)
    rw [hlow _ (by unfold packVar; omega), hV q hq]
  have hA4 : AtCut slay ⟨(baseR ++ slotR x (s + 1)) ++ restR r zs p, embWords x s ++ ([] ++ (bodyW r zs x ++ W)), []⟩ V' st3.data :=
    AtCut.of hA3.1 hR3 (fun u hu i hi ↦ (List.mem_append.mp hu).elim (fun h ↦ hpack u h i hi) fun h ↦ hA3.word h hi) (fun q hq ↦ absurd hq List.not_mem_nil) fun q hq ↦ hA3.align hq
  have hA5 := AtCut.setV (V' := V) (vr := []) hA4 (fun i hi ↦ (hlow i hi).symm) (fun q hq ↦ (hreg3 q hq).2) (fun u hu ↦ (List.mem_append.mp hu).elim (fun h ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_range] at hq
      simp only [lowB, decide_eq_true_eq]
      unfold packVar
      omega) fun h ↦ hlowW u h) (fun q hq ↦ absurd hq List.not_mem_nil) hR3
  have hR5 := AtCut.regs_all hA5 fun q hq ↦ (hreg3 q hq).1
  refine ⟨hpc3, AtCut.sub hA5 (fun q hq ↦ hR5 q (by
      show q ∈ (baseR ++ slotR x (s + 1)) ++ restR r zs p
      rw [List.append_assoc]
      exact hq)) (fun u hu ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil), Keeps.trans (Keeps.setV hlow hK2) (Keeps.setV hlow hK3)⟩
  rcases List.mem_append.mp hu with h | h
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

/-- **One body of the embedding loop**: from directive 575 of body `k` to 575 of body `k + 1`. `W`: any other words, apart from what the body writes. -/
theorem body_ok (hp : Placed code k0) {r zs k : ℕ} (hr : r < 5) (hzs : zs < 16) (hk : k < 19) (hnext : nextB r zs k = true) (hemb : EmbedOk)
    (hstore : storeB ((k + 1) / 4) ((k + 1) % 4) = true) {block : ℕ → BitVec 64} {W : List Write}
    (hW : ∀ w ∈ W, lowB w.v = true ∧ carryB wrN w = true ∧ carryB (wrS ((k + 1) / 4) ((k + 1) % 4)) w = true)
    (hV : ∀ q < 32, V (packVar ((k + 1) / 4) q ((k + 1) % 4)) = (embedR (words block (embPos r zs (k + 1))) q).setWidth 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k0 + 575)) (hB : BlockAt V block st.data)
    (hA : AtCut slay ⟨(bodyT r zs (k / 4) (k % 4 + 1) (embPos r zs k)).regs, bodyW r zs (k / 4) ++ W, []⟩ V st.data) (hC : RgIn C.Rd C.Wr slay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k0 + 575) ∧
      AtCut slay ⟨(bodyT r zs ((k + 1) / 4) ((k + 1) % 4 + 1) (embPos r zs (k + 1))).regs, bodyW r zs ((k + 1) / 4) ++ (embWords ((k + 1) / 4) ((k + 1) % 4) ++ W), []⟩ V st'.data ∧
      Keeps slay V st.data st'.data) st := by
  have hR0 := AtCut.regs_all hA fun q hq ↦ (bodyT_regs _ _ _ _ _ q hq).1
  have hA0 : AtCut slay (bodyT r zs (k / 4) (k % 4 + 1) (embPos r zs k)) V st.data :=
    AtCut.sub hA hR0 (fun w hw ↦ List.mem_append_left _ hw) fun p hp ↦ absurd hp List.not_mem_nil
  refine (carry_ok hp hnext hpc hA0 hC (W := W) (R := []) (AtCut.bytes hA (fun w hw ↦ List.mem_append_right _ hw) fun w hw ↦ (hW w hw).2.1) fun p hp ↦ absurd hp List.not_mem_nil).bindR
    fun st1 ⟨hpc1, ⟨lf1, _, hP1, hm1⟩, hA1, hK1⟩ ↦ ?_
  exact (fill_ok hp (by omega) (by omega) hemb hstore (fun w hw ↦ ⟨(hW w hw).1, (hW w hw).2.2⟩) hV hpc1 hA1 (loads_ok (by unfold embPos; omega) hB hm1 hP1) (hC.keeps hK1)).monoR
    fun st' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hK1.trans h3⟩

end

end

#guard_axioms body_ok

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
