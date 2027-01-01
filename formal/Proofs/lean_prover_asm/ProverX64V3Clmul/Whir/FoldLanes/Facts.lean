module

public import ProverX64V3Clmul.Whir.FoldLanes.Contract
public import ProverX64V3Clmul.Whir.FoldLanes.Checks
public import ProverX64V3Clmul.Whir.Kernels.Place

/-!
# `fold_lanes`' job: what each cut knows

- `locP`, `accP`: the places of the locals and of the accumulators, from the entry's RSP. `place`: their numbers; `own_acc`, `own_blk`: they are the claim's stack.
- `Xc`: a claim of the job, `G`: the job's words, which every cut has. `con_ok`, `words_at`: memory holds them at the trampoline's entry.
- `nums`: the numbers of a chunk of the claim: `m8` eights of elements.
- `Qt`, `Qk`, `Ql`, `Qb`, `Qs`, `Qo`: the ghosts of a chunk, of its bounds, of a lane, of eight words of a lane, of eight elements, and of their reductions.
- `AccOk f`: block `b` of the accumulators holds the sum over the first `f b` lanes, unreduced. `AccOk.congr`: it stays while the accumulators' bytes do.
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Statement.Commit (KsAt)
open ProverAsm.Field.Lanes (tab0 tab1 red)

@[expose] public section

/-- A claim of the job. -/
abbrev Xc [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) (c : Claim) (m : MachineData) (S : Nat) : Ctx := ⟨foldLanesJob A es n, c, m, S⟩

/-- The place of the locals, with the return address of a call, and of the accumulators. -/
def locP (m : MachineData) : BitVec 64 := ((rspOf m - 48#64) &&& BitVec.ofNat 64 (2 ^ 64 - 32)) - 24680#64
def accP (m : MachineData) : BitVec 64 := locP m + 72#64

/-- **The job's words.** -/
def G [Kraken.Labels] (A : FoldLanesAt) (es : List (E × List K)) (n : Nat) (m : MachineData) : Nat → BitVec 64
  | 18 => addrOf ".LCPI669_0"
  | 19 => gotAddr "memset"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 512
  | 25 => BitVec.ofNat 64 n
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.lv + 8#64
  | 29 => A.lp
  | 30 => BitVec.ofNat 64 es.length
  | 31 => A.lv
  | 40 => locP m
  | 41 => accP m
  | _ => 0

/-- The place of element `j`. -/
def ent (A : FoldLanesAt) (j : Nat) : BitVec 64 := A.base + BitVec.ofNat 64 (24 * j)

/-- The eights of chunk `t`. -/
def m8 (n t : Nat) : Nat := min (n - 512 * t) 512 / 8

/-- The eights of its chunk that lane `i` fills, at most `64`. -/
def fill (es : List (E × List K)) (t i : Nat) : Nat := min 64 ((laneOf es i).length / 8 - 64 * t)

/-- The chunk. -/
def Qt (t : Nat) (g : Nat → BitVec 64) : Prop :=
  g 50 = BitVec.ofNat 64 t ∧ g 54 = 0#64 - BitVec.ofNat 64 (64 * t) ∧ g 55 = BitVec.ofNat 64 (4096 * t + 32)

/-- Its bounds. -/
def Qk (A : FoldLanesAt) (n t : Nat) (g : Nat → BitVec 64) : Prop := Qt t g ∧ g 52 = BitVec.ofNat 64 (m8 n t) ∧ g 53 = ent A (512 * t)

/-- **Lane `i`.** -/
def Ql (A : FoldLanesAt) (es : List (E × List K)) (n t i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qk A n t g ∧ i < es.length ∧ g 57 = A.lp + BitVec.ofNat 64 (40 * i) ∧ g 59 = A.lp + BitVec.ofNat 64 (40 * es.length) ∧ g 62 = BitVec.ofNat 64 (64 * t)

/-- **Eight `b` of its words.** -/
def Qb (A : FoldLanesAt) (es : List (E × List K)) (n t i : Nat) (m : MachineData) (b : Nat) (g : Nat → BitVec 64) : Prop :=
  Ql A es n t i g ∧ b < fill es t i ∧ g 63 = A.sp i + BitVec.ofNat 64 (64 * (64 * t + b)) ∧ g 64 = accP m + BitVec.ofNat 64 (384 * b) ∧
    g 65 = BitVec.ofNat 64 (384 * fill es t i) ∧ g 66 = A.sp i + BitVec.ofNat 64 (64 * (64 * t + b) + 32) ∧ g 67 = BitVec.ofNat 64 (384 * b)

/-- **Eight `b` of the elements.** -/
def Qs (A : FoldLanesAt) (n t : Nat) (m : MachineData) (b : Nat) (g : Nat → BitVec 64) : Prop :=
  Qk A n t g ∧ b < m8 n t ∧ g 64 = accP m + BitVec.ofNat 64 (384 * b) ∧ g 68 = BitVec.ofNat 64 (192 * b) ∧ g 69 = BitVec.ofNat 64 (192 * m8 n t) ∧
    g 70 = ent A (512 * t + 8 * b)

/-- **The same reduced.** -/
def Qo (A : FoldLanesAt) (es : List (E × List K)) (n t : Nat) (m : MachineData) (b : Nat) (g : Nat → BitVec 64) : Prop :=
  Qs A n t m b g ∧ ∀ e < 8, ∀ l < 3, g (100 + 3 * e + l) = limb (sumE es es.length (512 * t + 8 * b + e)) l

/-- The word at `a`. -/
def wd (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- **The accumulators**: block `b` of them holds the sum over the first `f b` lanes, each limb as a product not yet reduced. -/
def AccOk (m : MachineData) (es : List (E × List K)) (n t : Nat) (f : Nat → Nat) (d : DataMem) : Prop :=
  ∀ b < m8 n t, ∀ h < 2, ∀ l < 3, ∀ v < 4, red (wd d (accP m + BitVec.ofNat 64 (384 * b + 8 * slot h l v 0)))
    (wd d (accP m + BitVec.ofNat 64 (384 * b + 8 * slot h l v 1))) = limb (sumE es (f b) (512 * t + 8 * b + (4 * h + v))) l

end

public section

theorem slot_lt {h l v p : Nat} (hh : h < 2) (hl : l < 3) (hv : v < 4) (hp : p < 2) : slot h l v p < 48 := by unfold slot; omega

/-! ## Words in memory -/

theorem wd_of {d : DataMem} {a v : BitVec 64} (h : ∀ j < 8, d.get? (a + BitVec.ofNat 64 j) = some (byteOf v j)) : wd d a = v := by
  rw [wd, (wordAt_of_bytes h).2, ofNat_toNat]

theorem wd_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) : wd d' a = wd d a := by
  rw [wd, wd, wordOf_congr h]

theorem load_wd [Kraken.Labels] {env : Env} {r off : Nat} {a : BitVec 64} (ha : env.base r + BitVec.ofNat 64 off = a)
    (hm : ∀ j < 8, (env.mem0.get? (a + BitVec.ofNat 64 j)).isSome) : env.load r off 8 = wd env.mem0 a :=
  LibcWitness.load_of_wordAt ⟨by rw [ha]; exact hm, by rw [ha]⟩

/-- **The accumulators stay while their bytes do.** -/
theorem AccOk.congr {m : MachineData} {es : List (E × List K)} {n t : Nat} {f f' : Nat → Nat} {d d' : DataMem} (h : AccOk m es n t f d)
    (he : ∀ b < m8 n t, f' b = f b) (hd : ∀ i < 24576, d'.get? (accP m + BitVec.ofNat 64 i) = d.get? (accP m + BitVec.ofNat 64 i)) : AccOk m es n t f' d' := by
  intro b hb h1 hh l hl v hv
  have hb64 : b < 64 := by unfold m8 at hb; omega
  have w : ∀ p < 2, wd d' (accP m + BitVec.ofNat 64 (384 * b + 8 * slot h1 l v p)) = wd d (accP m + BitVec.ofNat 64 (384 * b + 8 * slot h1 l v p)) := fun p hp ↦
    wd_congr fun j hj ↦ by
      have := slot_lt hh hl hv hp
      rw [add_ofNat_add]; exact hd _ (by omega)
  rw [w 0 (by decide), w 1 (by decide), he b hb]
  exact h b hb h1 hh l hl v hv

/-- **Cleared accumulators** hold the empty sums. -/
theorem AccOk.zero {m : MachineData} {es : List (E × List K)} {n t : Nat} {d : DataMem} (h : ∀ i < 24576, d.get? (accP m + BitVec.ofNat 64 i) = some 0) :
    AccOk m es n t (fun _ ↦ 0) d := by
  intro b hb h1 hh l hl v hv
  have hb64 : b < 64 := by unfold m8 at hb; omega
  have w : ∀ p < 2, wd d (accP m + BitVec.ofNat 64 (384 * b + 8 * slot h1 l v p)) = 0 := fun p hp ↦ wd_of fun j hj ↦ by
    have := slot_lt hh hl hv hp
    rw [add_ofNat_add, h _ (by omega)]
    exact congrArg some ((by decide : ∀ j < 8, (0 : UInt8) = byteOf 0 j) j hj)
  rw [w 0 (by decide), w 1 (by decide), sumE_zero, limb_zero]
  rfl

/-! ## The places on the stack -/

theorem and32 (x : BitVec 64) : (x &&& BitVec.ofNat 64 (2 ^ 64 - 32)).toNat = x.toNat / 32 * 32 := by
  have e : x &&& BitVec.ofNat 64 (2 ^ 64 - 32) = (x >>> 5) <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : (BitVec.ofNat 64 (2 ^ 64 - 32)).getLsbD i = decide (5 ≤ i) := (by decide : ∀ i < 64, (BitVec.ofNat 64 (2 ^ 64 - 32)).getLsbD i = decide (5 ≤ i)) i hi
    rw [BitVec.getLsbD_and, this, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : 5 ≤ i
    · simp [h, hi, show 5 + (i - 5) = i by omega]
    · simp [h, show i < 5 by omega]
  have := x.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

variable [Kraken.Labels] {A : FoldLanesAt} {es : List (E × List K)} {n : Nat} {c : Claim} {m : MachineData} {S B : Nat} {g : Nat → BitVec 64}

/-- **Where the code's stack is**: the locals `72` bytes, the accumulators above them, all below the pushes, and room for the runtime below. -/
theorem place (h : Ok L.F (Xc A es n c m S)) (hS : frame + B ≤ S) :
    (rspOf m).toNat - S + B ≤ (locP m).toNat ∧ (accP m).toNat = (locP m).toNat + 72 ∧ (accP m).toNat + 24576 + 48 < (rspOf m).toNat ∧
      (locP m).toNat % 32 = 24 ∧ (locP m).toNat + 24728 ≤ (rspOf m).toNat := by
  have h1 := h.rsp
  have h16 := h.rule.align
  simp only at h1 h16
  unfold frame at hS
  have e1 : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := toNat_sub (n := 48) (by omega)
  have e2 : (locP m).toNat = ((rspOf m).toNat - 48) / 32 * 32 - 24680 := by
    rw [locP, show (24680#64) = BitVec.ofNat 64 24680 from rfl, toNat_sub (by rw [and32, e1]; omega), and32, e1]
  have e3 : (accP m).toNat = (locP m).toNat + 72 := by
    rw [accP, BitVec.toNat_add, show (72#64).toNat = 72 from rfl]
    have := (rspOf m).isLt
    omega
  omega

/-- Bytes below the pushes are the claim's stack. -/
theorem stReg {b : BitVec 64} {N : Nat} (hN : 0 < N) (h1 : (rspOf m).toNat - S ≤ b.toNat)
    (h2 : b.toNat + N + 48 ≤ (rspOf m).toNat) : StReg L.F (Xc A es n c m S) b N := by
  have h3 := (rspOf m).isLt
  have hw : NoWrap b N := by unfold NoWrap; omega
  refine ⟨hw, hN, fun i hi ↦ ?_⟩
  rw [toNat_off hw hi]
  show (rspOf m).toNat - S ≤ _ ∧ _ + 48 < (rspOf m).toNat
  omega

theorem own_loc (h : Ok L.F (Xc A es n c m S)) (hS : frame + B ≤ S) (h40 : g 40 = locP m) : StOwn L.F (Xc A es n c m S) loc g := by
  obtain ⟨p1, p2, p3, -⟩ := place h hS
  refine ⟨fun p hp ↦ ?_, by simp [loc]⟩
  obtain rfl : p = (40, 72) := List.mem_singleton.mp hp
  simp only [h40]
  exact stReg (by decide) (by omega) (by omega)

/-- The locals, and `N` bytes of the accumulators. -/
theorem own_two (h : Ok L.F (Xc A es n c m S)) (hS : frame + B ≤ S) (h40 : g 40 = locP m) {j N o : Nat} (hN : 0 < N) (ho : o + N ≤ 24576)
    (hj : g j = accP m + BitVec.ofNat 64 o) : StOwn L.F (Xc A es n c m S) (loc ++ [(j, N)]) g := by
  obtain ⟨p1, p2, p3, -⟩ := place h hS
  have e : (g j).toNat = (accP m).toNat + o := by
    have := (rspOf m).isLt
    rw [hj, toNat_off (n := o + N) (by unfold NoWrap; omega) (by omega)]
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [loc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [h40]; exact stReg (by decide) (by omega) (by show _ + 72 + 48 ≤ _; omega)
    · exact stReg hN (by simp only; omega) (by simp only; omega)
  · simp only [loc, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true]
    unfold Apart
    rw [h40, show locN = 72 from rfl]; omega

/-- A byte of the accumulators is below the pushes. -/
theorem acc_off (h : Ok L.F (Xc A es n c m S)) (hS : frame + B ≤ S) {i : Nat} (hi : i < 24576) :
    (accP m + BitVec.ofNat 64 i).toNat = (accP m).toNat + i ∧ (accP m + BitVec.ofNat 64 i).toNat + L.F < (rspOf m).toNat ∧
      (rspOf m).toNat - S ≤ (accP m + BitVec.ofNat 64 i).toNat := by
  obtain ⟨p1, p2, p3, -⟩ := place h hS
  have := (rspOf m).isLt
  have e := toNat_off (a := accP m) (n := 24576) (by unfold NoWrap; omega) hi
  refine ⟨e, ?_, by omega⟩
  show _ + 48 < _
  omega

/-! ## The chunk -/

/-- **The numbers of chunk `t` of the claim.** -/
theorem nums (h : Ok L.F (Xc A es n c m S)) {t : Nat} (ht : t < c.stop) :
    512 * t < n ∧ (foldLanesJob A es n).lo t = 512 * t ∧ (foldLanesJob A es n).lo (t + 1) = 512 * t + 8 * m8 n t ∧ 512 * t + 8 * m8 n t ≤ n ∧
      0 < m8 n t ∧ m8 n t ≤ 64 ∧ A.base.toNat + 24 * n < 2 ^ 64 := by
  have hle := h.le
  obtain ⟨a1, a2, a3, a4⟩ := lo_facts (J := foldLanesJob A es n) (t := t) (show 0 < 512 by decide) (Nat.lt_of_lt_of_le ht hle)
  have a1 : 512 * t < n := a1
  have hd : 8 ∣ n := h.inv.src.2.2.2.1
  have a3 : (foldLanesJob A es n).lo (t + 1) = 512 * t + min (n - 512 * t) 512 := a3
  refine ⟨a1, a2, ?_, ?_, ?_, ?_, h.inv.fits⟩
  · rw [a3]; unfold m8; omega
  all_goals unfold m8; omega

/-- Lane `i`: whole eights, and as many as the chunk needs. -/
theorem lane_len (h : Ok L.F (Xc A es n c m S)) {t i : Nat} (ht : t < c.stop) (hi : i < es.length) :
    64 * t < (laneOf es i).length / 8 ∧ m8 n t ≤ fill es t i ∧ fill es t i ≤ 64 ∧ 64 * t + fill es t i ≤ (laneOf es i).length / 8 := by
  obtain ⟨a1, -, -, a4, a5, a6, -⟩ := nums h ht
  obtain ⟨h1, h2⟩ := h.inv.src.2.2.2.2 i hi
  unfold fill
  omega

/-- **The regions of every cut are bytes that the claim reads.** -/
theorem con_ok (h : Ok L.F (Xc A es n c m S)) : ConOk (Xc A es n c m S) L (G A es n m) := by
  obtain ⟨⟨-, -, -, -, t1, -⟩, -, ⟨n1, n2, n3, n4, n5⟩, -⟩ := h.inv.src
  obtain ⟨w1, w2, w3⟩ := h.inv.noWrap
  intro p hp
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  · exact whole w1 (by decide) fun _ hp ↦ .inl (.inl hp)
  · exact whole w2 (by decide) fun _ hp ↦ .inl (.inr (.inl hp))
  · exact whole w3 (by decide) fun _ hp ↦ .inl (.inr (.inr hp))
  · exact whole n1 (by decide) fun _ hp ↦ .inr (.inl hp)
  · exact whole n2 (by decide) fun _ hp ↦ .inr (.inr (.inl hp))
  · exact whole n3 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inl hp)))
  · exact whole (tab_noWrap t1.2 (.inl rfl)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  · exact whole n5 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))

/-- **Memory holds the job's words at the entry.** -/
theorem words_at (h : Ok L.F (Xc A es n c m S)) {env : Env} (hb : ∀ j < 9, env.base j = ([g0 (Xc A es n c m S) L.F (G A es n m) 17, A.data, A.e, A.v,
      A.cl, A.u, A.lv + 8#64, addrOf ".LCPI669_0", gotAddr "memset"] : List (BitVec 64)).getD j 0) (hv : ∀ j, 18 ≤ j → j < 42 → env.vars j = G A es n m j) :
    ∀ w ∈ L.words, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  obtain ⟨⟨h1, h2, h3, h4, t1, hg⟩, -⟩ := h.inv.src
  have i1 := h.inv.data
  have i2 := h.inv.cl
  have i3 := h.inv.view
  have i4 := h.inv.base
  have i5 : WordAt m.dmem (A.v + 8#64) 8 512 := h.inv.widthAt
  have i6 := h.inv.len
  have W : ∀ {j off v : Nat} {a : BitVec 64} {s : Sym}, env.base j = a → WordAt m.dmem (a + BitVec.ofNat 64 off) 8 v → (s.eval env).toNat = v → ∀ i < 8,
      m.dmem.get? (env.base j + BitVec.ofNat 64 (off + i)) = some (byteOf (s.eval env) i) := fun {j off v a s} ha hw hs i hi ↦ by
    rw [ha, ← add_ofNat_add]; exact byte_of_word hw hs hi
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have P : ∀ j : Nat, (Sym.eval env (.ptr j 0)) = env.base j := fun j ↦ BitVec.add_zero _
  have V : ∀ j, 18 ≤ j → j < 42 → Sym.eval env (.var j) = G A es n m j := hv
  have lt : ∀ {a : BitVec 64} {v : Nat}, WordAt m.dmem a 8 v → (BitVec.ofNat 64 v).toNat = v := fun {a v} hv ↦ toNat_ofNat_of (LibcWitness.WordAt.lt64 hv)
  intro w' hw
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W (hb 1 (by decide)) (by rw [z]; exact i1) (by rw [P, hb 2 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) (by rw [z]; exact i2) (by rw [P, hb 4 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) i3 (by rw [P, hb 3 (by decide)]; rfl)
  · exact W (hb 3 (by decide)) (by rw [z]; exact i4) (by rw [V 23 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i5 (by rw [V 24 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i6 (by rw [V 25 (by decide) (by decide)]; exact lt i6)
  · exact W (hb 4 (by decide)) (by rw [z]; exact h1) (by rw [P, hb 5 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (by rw [z]; exact h2) (by rw [V 31 (by decide) (by decide)]; rfl)
  · exact W (hb 6 (by decide)) (by rw [z]; exact h3) (by rw [V 29 (by decide) (by decide)]; rfl)
  · exact W (hb 6 (by decide)) h4 (by rw [V 30 (by decide) (by decide)]; exact lt h4)
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 0) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 8) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 16) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 24) t1.1 (by decide) hi
  · exact W (hb 8 (by decide)) (by rw [z]; exact hg) rfl

/-! ## The regions that the cuts read -/

theorem lane_reg (h : Ok L.F (Xc A es n c m S)) {i : Nat} (hi : i < es.length) : RdReg (Xc A es n c m S) (A.lp + BitVec.ofNat 64 (40 * i)) 40 :=
  rdReg_sub h.inv.src.2.2.1.2.2.2.1 (by omega) (by decide) fun _ hq ↦ .inr (.inr (.inr (.inr (.inl hq))))

theorem words_reg (h : Ok L.F (Xc A es n c m S)) {i j : Nat} (hi : i < es.length) (hj : j < (laneOf es i).length / 8) :
    RdReg (Xc A es n c m S) (A.sp i + BitVec.ofNat 64 (64 * j)) 64 :=
  rdReg_sub (h.inv.src.2.1 i hi).2.2.2.1 (by omega) (by decide) fun _ hq ↦ .inr (.inr (.inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))))

/-! ## Alignments -/

omit [Kraken.Labels] in
theorem alignAt_ok [Kraken.Labels] {env : Env} {r o k : Nat} (hk : k < 64) (h : (env.base r + BitVec.ofNat 64 o).toNat % 2 ^ k = 0) :
    ((alignFactAt r o (2 ^ k)).1.eval env).toNat < (alignFactAt r o (2 ^ k)).2 := by
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 (2 ^ k - 1))).toNat < 1
  rw [BitVec.ofInt_natCast, and64, BitVec.toNat_and, toNat_ofNat_of (a := 2 ^ k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, h]
  exact Nat.one_pos

end

end ProverX64V3Clmul.Whir.FoldLanes
