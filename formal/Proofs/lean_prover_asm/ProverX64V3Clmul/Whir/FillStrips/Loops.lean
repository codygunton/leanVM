module

public import ProverX64V3Clmul.Whir.FillStrips.Dedup
public import ProverX64V3Clmul.Whir.RunReplica.Prod

/-!
# The sparse transform's first pass: a block's three loops

A block of step `s` is two halves of `2^s` elements of `data`, from word `B` on, and its twiddle `t`. `z` is `true` for a dense step.

- `BC`: what the loops ask of a block: the facts `Q` of the ghosts and `R0` of the rest of memory that they keep. `Pl2`: the places of a turn.
- `turnB`: **the words after a turn**. `mulLoop`, `xorLoop`, `vecLoop`: each loop, from its first turn to the block's end (`AtZ`), or to its last words (`mulLoop` at `s = 1`).
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 xor64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw bw bw_next bw_next0 bw_rest bw_off tabN)
open ProverAsm.Field.Lanes (rp)

@[expose] public section

/-- **What a block's loops keep**, and the sizes. -/
structure BC [Kraken.Labels] (A : FillAt) (D : FillData) (c : Claim) (b1 b3 : BitVec 64 × Nat) (z : Bool) (s B : Nat) (t : BitVec 64) (Q : (Nat → BitVec 64) → Prop) (R0 : DataMem → Prop) : Prop where
  st : ∀ g g', (∀ i < 110, i ≠ 57 → i ≠ 59 → i ≠ 60 → i ≠ 61 → i ≠ 84 → i ≠ 85 → g' i = g i) → Q g → Q g'
  q56 : ∀ g, Q g → g 56 = b1.1 + BitVec.ofNat 64 (8 * B)
  q58 : ∀ g, Q g → g 58 = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s))
  q78 : ∀ g, Q g → g 78 = t
  q86 : ∀ g, Q g → z = false → g 86 = BitVec.ofNat 64 (24 * 2 ^ s)
  q50 : ∀ g, Q g → g 50 = b1.1
  q92 : ∀ g, Q g → z = false → g 92 = BitVec.ofNat 64 B
  mem : ∀ d0 d', (∀ q, fillW A D c q ∨ InRange b3.1 b3.2 q → d'.get? q = d0.get? q) → R0 d0 → R0 d'
  le : B + 2 * (3 * 2 ^ s) ≤ 3072
  hs : s < 10

/-- **The places of a turn**, `m` words of each half done. -/
structure Pl2 (b1 : BitVec 64 × Nat) (B H m : Nat) (g : Nat → BitVec 64) : Prop where
  g57 : g 57 = b1.1 + BitVec.ofNat 64 (8 * (B + m))
  g59 : g 59 = b1.1 + BitVec.ofNat 64 (8 * (B + H + m))

/-- **What memory holds** after `m` words of each half. -/
def BM (R0 : DataMem → Prop) (b1 : BitVec 64 × Nat) (w0 : Nat → BitVec 64) (t : BitVec 64) (B H m : Nat) (d : DataMem) : Prop := R0 d ∧ DW b1 (bw w0 t B H m) d

/-- **After a block.** -/
def AtZ [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 b2 b3 : BitVec 64 × Nat) (d : DataMem) (z : Bool) (s B : Nat) (t : BitVec 64) (Q : (Nat → BitVec 64) → Prop)
    (R0 : DataMem → Prop) (w0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g, AT2 A D c m S k b b1 b2 b3 d (cZ z s (pd b)) (fun g d ↦ Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (3 * 2 ^ s) d) g st

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b z : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s B H n u : Nat} {g : Nat → BitVec 64}
  {t : BitVec 64} {Q : (Nat → BitVec 64) → Prop} {R0 : DataMem → Prop} {w0 : Nat → BitVec 64}

section
variable [Host] {k : Nat} {st st' : MachineState} {env : Env} {X : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

theorem pl2Own (h : Hd A D c m S b1 b2 b3 w d) (hp : Pl2 b1 B H u g) (hn : 0 < n) (hmn : u + n ≤ H) (hb : B + 2 * H ≤ 3072) :
    OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) [(57, 8 * n), (59, 8 * n)] g := by
  have z1 := h.z1
  have N1 := (h.sg.blk b1 (by simp)).1
  refine own2 ?_ ?_ ?_
  · rw [hp.g57]; exact blkReg (by simp) N1 (by omega) (by omega)
  · rw [hp.g59]; exact blkReg (by simp) N1 (by omega) (by omega)
  · rw [hp.g57, hp.g59]; unfold Apart; rw [toNat_off N1 (by omega), toNat_off N1 (by omega)]; omega

/-- **The words that a turn loads** are the halves' next ones. -/
theorem loadB (sX : Shape (L (pd b)) [] [(57, 8 * n), (59, 8 * n)] X) (hp : Pl2 b1 B H u g) (hmn : u + n ≤ H) (hb : B + 2 * H ≤ 3072)
    (hT : DW b1 (bw w0 t B H u) st.data.dmem) {l : Nat} (hl : l < n) :
    (Sym.load 22 (8 * l) 8).eval (X.envAt k g st.data) = w0 (B + (u + l)) ∧ (Sym.load 23 (8 * l) 8).eval (X.envAt k g st.data) = w0 (B + H + (u + l)) := by
  have hr := bw_rest (w := w0) (t := t) (b := B) (h := H) (m := u) (q := u + l) (by omega) (by omega)
  have r22 : (X.envAt k g st.data).regions[22]? = some (g 57, 8 * n) := sX.own_get (i := 0) rfl g
  have r23 : (X.envAt k g st.data).regions[23]? = some (g 59, 8 * n) := sX.own_get (i := 1) rfl g
  constructor
  · refine load_word (b := b1.1 + BitVec.ofNat 64 (8 * (B + (u + l)))) (by rw [Env.base_eq r22, hp.g57, add_ofNat_add]; congr 2; omega) ?_
    rw [← hr.1]; exact hT _ (by omega)
  · refine load_word (b := b1.1 + BitVec.ofNat 64 (8 * (B + H + (u + l)))) (by rw [Env.base_eq r23, hp.g59, add_ofNat_add]; congr 2; omega) ?_
    rw [← hr.2]; exact hT _ (by omega)

/-- **The words after a turn.** -/
theorem turnB (h : Hd A D c m S b1 b2 b3 w d) (sX : Shape (L (pd b)) [] [(57, 8 * n), (59, 8 * n)] X) (hp : Pl2 b1 B H u g) (hn : 0 < n) (hmn : u + n ≤ H) (hb : B + 2 * H ≤ 3072)
    (hT : DW b1 (bw w0 t B H u) st.data.dmem) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) {f1 f2 : Nat → Sym} (s1 : stores 22 0 n f1 SS = true)
    (e1 : ∀ l < n, (f1 l).eval (X.envAt k g st.data) = bw w0 t B H (u + n) (B + (u + l))) {lim : List (Nat × Nat × Nat)}
    (hlim : (lim = [(22, 0, 8 * n), (23, 0, 8 * n)] ∧ stores 23 0 n f2 SS = true ∧ ∀ l < n, (f2 l).eval (X.envAt k g st.data) = bw w0 t B H (u + n) (B + H + (u + l))) ∨
      (lim = [(22, 0, 8 * n)] ∧ ∀ l < n, bw w0 t B H (u + n) (B + H + (u + l)) = w0 (B + H + (u + l))))
    (hk : ∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) :
    DW b1 (bw w0 t B H (u + n)) st'.data.dmem ∧ ∀ q, fillW A D c q ∨ InRange b3.1 b3.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have z1 := h.z1
  have N1 := (h.sg.blk b1 (by simp)).1
  have N3 := (h.sg.blk b3 (by simp)).1
  have r22 : (X.envAt k g st.data).regions[22]? = some (g 57, 8 * n) := sX.own_get (i := 0) rfl g
  have r23 : (X.envAt k g st.data).regions[23]? = some (g 59, 8 * n) := sX.own_get (i := 1) rfl g
  have v1 : (g 57).toNat = b1.1.toNat + 8 * (B + u) := by rw [hp.g57, toNat_off N1 (by omega)]
  have v2 : (g 59).toNat = b1.1.toNat + 8 * (B + H + u) := by rw [hp.g59, toNat_off N1 (by omega)]
  have inX : ∀ q, InLim (X.envAt k g st.data) lim q → (b1.1.toNat + 8 * (B + u) ≤ q.toNat ∧ q.toNat < b1.1.toNat + 8 * (B + u + n)) ∨
      (lim = [(22, 0, 8 * n), (23, 0, 8 * n)] ∧ b1.1.toNat + 8 * (B + H + u) ≤ q.toNat ∧ q.toNat < b1.1.toNat + 8 * (B + H + u + n)) := by
    have one : ∀ q, InLim (X.envAt k g st.data) [(22, 0, 8 * n)] q → b1.1.toNat + 8 * (B + u) ≤ q.toNat ∧ q.toNat < b1.1.toNat + 8 * (B + u + n) := fun q hq ↦ by
      have := inLim1 r22 hq; omega
    intro q hq
    rcases hlim with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases inLim_append.mp (show InLim _ ([(22, 0, 8 * n)] ++ [(23, 0, 8 * n)]) q from hq) with hq | hq
      · exact .inl (one q hq)
      · have := inLim1 r23 hq; exact .inr ⟨rfl, by omega⟩
    · exact .inl (one q hq)
  have hok := (h.cl2 (ids := True) (tb := 0) b).ok h.sg2
  have old : ∀ i < 3072, ¬ (B + u ≤ i ∧ i < B + u + n) → (lim = [(22, 0, 8 * n), (23, 0, 8 * n)] → ¬ (B + H + u ≤ i ∧ i < B + H + u + n)) → ∀ x : BitVec 64,
      bw w0 t B H u i = x → WordAt st'.data.dmem (b1.1 + BitVec.ofNat 64 (8 * i)) 8 x.toNat := fun i hi c1 c2 x e ↦ by
    have hW := hT i hi
    rw [e] at hW
    refine word_keep hok hk (fun o ho ↦ .inr (.inr ⟨b1, by simp, (in_blk N1 (by omega) ho).1⟩)) (fun o ho hq ↦ ?_) hW
    have h2 := (in_blk (i := i) N1 (by omega) ho).2
    rcases inX _ hq with hx | ⟨he, hx⟩
    · omega
    · have := c2 he; omega
  refine ⟨fun i hi ↦ ?_, fun q hq ↦ hk q (fun hs ↦ ?_) fun hx ↦ ?_⟩
  · by_cases c1 : B + u ≤ i ∧ i < B + u + n
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le c1.1
      have := word_new hm r22 (o := 0) s1 (by omega) (s := l) (by omega)
      rwa [hp.g57, add_ofNat_add, show 8 * (B + u) + 8 * (0 + l) = 8 * (B + u + l) by omega, e1 l (by omega), show B + (u + l) = B + u + l by omega] at this
    · by_cases c2 : B + H + u ≤ i ∧ i < B + H + u + n
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le c2.1
        rcases hlim with ⟨-, s2, e2⟩ | ⟨rfl, e2⟩
        · have := word_new hm r23 (o := 0) s2 (by omega) (s := l) (by omega)
          rwa [hp.g59, add_ofNat_add, show 8 * (B + H + u) + 8 * (0 + l) = 8 * (B + H + u + l) by omega, e2 l (by omega), show B + H + (u + l) = B + H + u + l by omega] at this
        · have h1 := e2 l (by omega)
          rw [show B + H + u + l = B + H + (u + l) by omega, h1]
          refine old _ (by omega) (by omega) (fun e ↦ by simp at e) _ ?_
          exact (bw_rest (by omega) (by omega)).2
      · exact old i hi c1 (fun _ ↦ c2) _ (bw_off c1 c2 hmn).symm
  · exact (hok.off q (LibcWitness.scratch_scratchRet hs)).2 (hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩)
  · have h1 : InRange b1.1 b1.2 q := (inRange_iff N1).2 (by rcases inX q hx with hx | ⟨-, hx⟩ <;> omega)
    rcases hq with hq | hq
    · exact ((h.sg.blk b1 (by simp)).2 q h1).2.2.1 hq
    · have e1 := (inRange_iff N1).1 h1
      have e2 := (inRange_iff N3).1 hq
      have := (List.pairwise_cons.1 h.sg2.apart).1 b1 (by simp)
      unfold Apart at this; omega

omit [Host] in
/-- The limits of a turn. -/
theorem limB (sX : Shape (L (pd b)) [] [(57, 8 * n), (59, 8 * n)] X) : ∀ r ∈ [(22, 0, 8 * n), (23, 0, 8 * n)], ∀ b' n', (X.regions g)[r.1]? = some (b', n') → r.2.2 ≤ n' := by
  intro r hr b' n' hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((sX.own_get (i := 0) rfl g).symm.trans hb)); exact Nat.le_refl _
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((sX.own_get (i := 1) rfl g).symm.trans hb)); exact Nat.le_refl _

/-- **The alignments** that the cuts of a block ask for. -/
theorem fBd (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b) {rx own : List (Nat × Nat)} (sX : Shape (L (pd b)) rx own X) (hc : ∀ j, 18 ≤ j → j < 50 → g j = Gj A D j)
    (hf : Fixed { m with dmem := d } (L (pd b)).F g) {m' : MachineData} : ∀ q ∈ fB, (q.1.eval (X.envAt k g m')).toNat < q.2 := by
  have hok := (h.cl2 (ids := True) (tb := 0) b).ok h.sg2
  obtain ⟨p1, p2, p3⟩ := base32 h.clm hb hok rfl hf
  have b0 : (X.envAt k g m').base 0 = g 17 := by
    refine Env.base_eq (n := (L (pd b)).F + 8) ?_
    show (X.regions g)[0]? = _; rw [Cut.regions_get, sX.rs]; rfl
  have b12 : (X.envAt k g m').base 12 = g 29 := by
    refine Env.base_eq (n := 32) ?_
    show (X.regions g)[12]? = _; rw [Cut.regions_get, sX.rs]; rfl
  have b13 : (X.envAt k g m').base 13 = g 30 := by
    refine Env.base_eq (n := 32) ?_
    show (X.regions g)[13]? = _; rw [Cut.regions_get, sX.rs]; rfl
  have fr : ∀ o, o < 1064 → o % 32 = 0 → ((alignFactAt 0 ((o : Nat) + 8 : Nat) 32).1.eval (X.envAt k g m')).toNat < 1 := fun o ho h32 ↦ by
    show (BinOp.apply .and .W64 ((Sym.ptr 0 ((o + 8 : Nat) : Int)).eval _) (BitVec.ofNat 64 31)).toNat < 1
    rw [ChunkWalk.ev_ptr, b0, and64, BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, toNat_ofNat_of (by omega)]
    omega
  intro q hq
  simp only [fB, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ChunkWalk.align_eval (e := 5) (by decide) ?_
    rw [b13, hc 30 (by decide) (by decide)]; exact (tabN h.clm.inv.src.tab).2
  · refine ChunkWalk.align_eval (e := 5) (by decide) ?_
    rw [b12, hc 29 (by decide) (by decide)]
    have := h.clm.inv.src.lanes.2
    rwa [show lanes.length = 32 by decide] at this
  · exact fr 320 (by decide) rfl
  · exact fr 640 (by decide) rfl
  · exact fr 672 (by decide) rfl
  · exact fr 704 (by decide) rfl
  · exact fr 928 (by decide) rfl
  · exact fr 960 (by decide) rfl
  · exact fr 992 (by decide) rfl

/-! ## The product -/

theorem shM_eval {hi : Nat → Sym} {l : Nat} (hl : l < 4) : (shM hi l).eval env = ProverAsm.Field.Lanes.spill ((hi l).eval env >>> 60) := by
  have e : ∀ j < 4, (vlaneAt ((List.range 4).map fun l ↦ ChunkWalk.shr60 (hi l)) j).eval env = (hi j).eval env >>> 60 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> exact ChunkWalk.shr60_eval _
  rw [shM, ChunkWalk.shuf_at4 (fun j hj ↦ by rw [e j hj]; exact ChunkWalk.nib_lt _) hl, e l hl]

/-- **The lower half's new word**, of the sum `x` of the two words, the twiddle `t` and the lower word `y`. -/
theorem prod_eval {lo hi : Nat → Sym} {l : Nat} (hl : l < 4) {x y : BitVec 64} (h1 : (lo l).eval env = ProverAsm.Field.Lanes.pl x t) (h2 : (hi l).eval env = ProverAsm.Field.Lanes.ph x t) :
    (lo l).eval env ^^^ (shM hi l).eval env ^^^ (((hi l).eval env + (hi l).eval env ^^^ (hi l).eval env) <<< 3) ^^^ (y ^^^ ((hi l).eval env + (hi l).eval env ^^^ (hi l).eval env)) = rp x t ^^^ y := by
  have h3 := shM_eval (env := env) (hi := hi) hl
  rw [h2] at h3
  rw [h1, h2, h3, show rp x t = ProverAsm.Field.Lanes.red (ProverAsm.Field.Lanes.pl x t) (ProverAsm.Field.Lanes.ph x t) from rfl, ProverAsm.Field.Lanes.red_asm]
  ac_rfl

theorem pM_eval {l : Nat} (hl : l < 4) {x y : BitVec 64} (hx : (Sym.load 22 (8 * l) 8).eval env = x) (hy : (Sym.load 23 (8 * l) 8).eval env = y) (ht : env.vars 78 = t) :
    (pM l).eval env = rp (x ^^^ y) t ^^^ y := by
  have hs : (sM l).eval env = x ^^^ y := by
    show BinOp.apply .xor .W64 _ _ = _
    rw [xor64, hx, hy, BitVec.xor_comm]
  have h1 : (loM l).eval env = ProverAsm.Field.Lanes.pl (x ^^^ y) t := by
    show BinOp.apply .clmul .W64 _ (env.vars 78) = _
    rw [ChunkWalk.clmul64, hs, ht]
  have h2 : (hiM l).eval env = ProverAsm.Field.Lanes.ph (x ^^^ y) t := by
    show BinOp.apply .clmulhi .W64 _ (env.vars 78) = _
    rw [ChunkWalk.clmulhi64, hs, ht]
  refine Eq.trans ?_ (prod_eval (lo := loM) (hi := hiM) hl (y := y) h1 h2)
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((loM l).eval env) ((shM hiM l).eval env)) (BinOp.apply .shl .W64
    (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((hiM l).eval env) ((hiM l).eval env)) ((hiM l).eval env)) (BitVec.ofNat 64 3)))
    (BinOp.apply .xor .W64 ((Sym.load 23 (8 * l) 8).eval env) (BinOp.apply .xor .W64 (BinOp.apply .add .W64 ((hiM l).eval env) ((hiM l).eval env)) ((hiM l).eval env))) = _
  simp only [xor64, add64, ChunkWalk.shl64 _ (show 3 < 64 by decide), hy]

/-! ## The loops -/

/-- The places of a turn, from the halves' starts. -/
theorem halfAl {X : Cut2} (sX : Shape (L (pd b)) [] [(57, 8 * n), (59, 8 * n)] X) {m' : MachineData} {s1 s2 : Sym} {o : Nat} (hp : Pl2 b1 B H u g)
    (e1 : s1.eval (X.envAt k g m') = b1.1 + BitVec.ofNat 64 (8 * (B + u) + o)) (e2 : s2.eval (X.envAt k g m') = b1.1 + BitVec.ofNat 64 (8 * (B + H + u) + o)) :
    ∀ q ∈ [(s1, 22, (o : Int)), (s2, 23, (o : Int))], q.1.eval (X.envAt k g m') = (X.envAt k g m').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have r22 : (X.envAt k g m').regions[22]? = some (g 57, 8 * n) := sX.own_get (i := 0) rfl g
  have r23 : (X.envAt k g m').regions[23]? = some (g 59, 8 * n) := sX.own_get (i := 1) rfl g
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Env.base_eq r22, hp.g57]; refine e1.trans ?_; rw [BitVec.ofInt_natCast, add_ofNat_add]
  · rw [Env.base_eq r23, hp.g59]; refine e2.trans ?_; rw [BitVec.ofInt_natCast, add_ofNat_add]

theorem ptrB {X : Cut2} (sX : Shape (L (pd b)) [] [(57, 8 * n), (59, 8 * n)] X) {m' : MachineData} (hp : Pl2 b1 B H u g) {o : Nat} :
    (Sym.ptr 22 (o : Int)).eval (X.envAt k g m') = b1.1 + BitVec.ofNat 64 (8 * (B + u) + o) ∧ (Sym.ptr 23 (o : Int)).eval (X.envAt k g m') = b1.1 + BitVec.ofNat 64 (8 * (B + H + u) + o) := by
  have r22 : (X.envAt k g m').regions[22]? = some (g 57, 8 * n) := sX.own_get (i := 0) rfl g
  have r23 : (X.envAt k g m').regions[23]? = some (g 59, 8 * n) := sX.own_get (i := 1) rfl g
  rw [ChunkWalk.ev_ptr, ChunkWalk.ev_ptr, Env.base_eq r22, Env.base_eq r23, hp.g57, hp.g59, add_ofNat_add, add_ofNat_add]; exact ⟨rfl, rfl⟩

theorem addP {j x y : Nat} {s' : Sym} {b' : BitVec 64} (h : env.vars j = b' + BitVec.ofNat 64 x) (hs : s'.eval env = BitVec.ofNat 64 y) : (addS (v j) s').eval env = b' + BitVec.ofNat 64 (x + y) := by
  show BinOp.apply .add .W64 (env.vars j) (s'.eval env) = _
  rw [add64, h, hs, add_ofNat_add]

section
variable {tr : MachineState → (MachineState → Prop) → Prop} (C0 : Ctx (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)) (Gj A D) code k tr)
  (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b) (hB : BC A D c b1 b3 z s B t Q R0)
include C0 h hB

omit h in
/-- **At the end of a block**, from a loop. -/
theorem goZ {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + (cZ z s (pd b)).i))
    {lim : List (Nat × Nat × Nat)} (hck : edge (L (pd b)) [] X (cZ z s (pd b)) SS lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n) (hQ : Q g)
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → BM R0 b1 w0 t B (3 * 2 ^ s) (3 * 2 ^ s) st'.data.dmem) :
    AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0 st' := by
  have sZ : Shape (L (pd b)) [] [] (cZ z s (pd b)) := by cases z <;> exact sCut
  have aZ : (cZ z s (pd b)).aliases = [] := by cases z <;> rfl
  have bZ : (cZ z s (pd b)).bounds = [] := by cases z <;> rfl
  exact C0.to (own := []) hA sX hoX sZ hm hpc hck hlim (by simp) noOwn (fun _ hq ↦ by rw [aZ] at hq; cases hq) (fun _ hq ↦ by rw [bZ] at hq; cases hq) fun hk ↦ ⟨hB.st g _ (fun _ _ _ _ _ _ _ _ ↦ rfl) hQ, mem hk⟩

include hb in
/-- **The loop with a product**, `u` turns of four words done. -/
theorem mulLoop (h2 : 2 ≤ s) : ∀ r u g st, 4 * (u + r + 1) = 3 * 2 ^ s →
    AT2 A D c m S k b b1 b2 b3 d (cM z s (pd b)) (fun g d ↦ (Q g ∧ Pl2 b1 B (3 * 2 ^ s) (4 * u) g ∧ g 60 = BitVec.ofNat 64 u ∧ g 61 = BitVec.ofNat 64 (4 * u)) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (4 * u) d) g st →
    Eventually tr (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
  have hle := hB.le
  have hM : Shape (L (pd b)) [] [(57, 8 * 4), (59, 8 * 4)] (cM z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have eM' : eM z s (pd b) = [.to (L (pd b)) (cM z s (pd b)) (cM z s (pd b)) [(57, .ptr 22 32), (59, .ptr 23 32), (60, lp (v 60) 1), (61, lp (v 61) 4)] [(moreM s, true)] (l2 32) xM,
      .to (L (pd b)) (cM z s (pd b)) (cZ z s (pd b)) [] [(moreM s, false)] (l2 32) xM] := by
    unfold eM; simp only [ite_eq_right (show ¬ s < 2 by omega)]
  intro r
  induction r with
  | zero | succ r ih =>
    intro u g st hu hA
    obtain ⟨⟨hQ, hP, g60, g61⟩, hR, hT⟩ := hA.p.p
    have hO := pl2Own h hP (n := 4) (by decide) (by omega) hle
    let env := (cM z s (pd b)).envAt k g st.data
    have hload := fun l hl ↦ loadB (k := k) (st := st) hM hP (n := 4) (by omega) hle hT (l := l) hl
    have e60 : (lp (v 60) 1).eval env = BitVec.ofNat 64 (u + 1) := add_eval (env := env) (s := v 60) g60 rfl
    have e61 : (lp (v 61) 4).eval env = BitVec.ofNat 64 (4 * (u + 1)) := add_eval (env := env) (s := v 61) g61 rfl
    have cm : (moreM s).eval env = !decide (3 * 2 ^ s / 4 = u + 1) := congrArg (!·) (eq_eval (env := env) (s := .lit (3 * 2 ^ s / 4)) rfl e60 (by omega) (by omega))
    have turn := fun {SS : SState} {st' : MachineState} (hm : Match env SS st'.data) (h4 : xM SS = true) hk ↦ turnB (lim := l2 32) h hM hP (n := 4) (by decide) (by omega) hle hT hm ((Bool.and_eq_true _ _).mp h4).1
      (fun l hl ↦ by
        obtain ⟨l1, l2⟩ := hload l hl
        show BinOp.apply .xor .W64 _ _ = _
        rw [xor64, l1, l2, BitVec.xor_comm]
        exact (bw_next (by omega) (by omega)).1.symm)
      (.inl ⟨rfl, ((Bool.and_eq_true _ _).mp h4).2, fun l hl ↦ by
        obtain ⟨l1, l2⟩ := hload l hl
        rw [pM_eval hl l1 l2 (hB.q78 g hQ)]
        exact (bw_next (by omega) (by omega)).2.symm⟩) hk
    refine C0.run hM hA (by simp) hO (kM b z s hB.hs (by omega)) ⟨?_, ?_, trivial⟩ (by
      rw [eM']
      refine ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;>
        obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck <;> have c1 := cm.symm.trans c1
      · first
        | (exfalso; simp at c1; omega)
        | have q57 : (Sym.ptr 22 32).eval env = b1.1 + BitVec.ofNat 64 (8 * (B + 4 * (u + 1))) := by
            exact Eq.trans (ptrB (o := 32) (m' := st.data) hM hP).1 (by congr 2)
          have q59 : (Sym.ptr 23 32).eval env = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + 4 * (u + 1))) := by
            exact Eq.trans (ptrB (o := 32) (m' := st.data) hM hP).2 (by congr 2)
          let g' := gOf [(57, .ptr 22 32), (59, .ptr 23 32), (60, lp (v 60) 1), (61, lp (v 61) 4)] env
          have hQ' : Q g' := hB.st g _ (fun i _ h1 h2 h3 h4 _ _ ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4])) hQ
          have hP' : Pl2 b1 B (3 * 2 ^ s) (4 * (u + 1)) g' := ⟨q57, q59⟩
          refine Exists.elim (C0.to hA hM hO hM hm hpc h3 (limB hM) (by simp) (pl2Own h hP' (n := 4) (by decide) (by omega) hle) ?_ (fBd h hb hM (fun j h1 h2 ↦ ?_) (hA.fixed.of_low fun j hj ↦ ?_)) fun hk ↦
            ⟨⟨hQ', hP', e60, e61⟩, hB.mem _ _ (turn hm h4 hk).2 hR, (turn hm h4 hk).1⟩) fun g'' h' ↦ ih (u + 1) g'' st' (by omega) h'
          · have m8 : (mulS (v 61) (.lit 8)).eval ((cM z s (pd b)).envAt k g' st'.data) = BitVec.ofNat 64 (4 * (u + 1) * 8) := RunReplica.mulS_eval (q := v 61) e61
            have al := halfAl (k := k) hM (m' := st'.data) (o := 0) hP' (Eq.trans (addP (j := 56) (hB.q56 _ hQ') m8) (by congr 2; omega)) (Eq.trans (addP (j := 58) (hB.q58 _ hQ') m8) (by congr 2; omega))
            exact al
          · exact (ChunkWalk.gOf_low (N := 50) (by rfl) _ h2).trans (hA.p.con j h1 h2)
          · exact ChunkWalk.gOf_low (N := 50) (by rfl) _ (by omega)
      · have c1 : 3 * 2 ^ s / 4 = u + 1 := by simpa using c1
        exact .done _ (goZ C0 hB hA hM hO hm hpc h3 (limB hM) hQ fun hk ↦ ⟨hB.mem _ _ (turn hm h4 hk).2 hR, by have := (turn hm h4 hk).1; rwa [show 4 * u + 4 = 3 * 2 ^ s by omega] at this⟩))
    · exact (eq_eval (env := env) (s := .lit (3 * 2 ^ s / 4 + 1)) rfl (s' := v 60) g60 (by omega) (by omega)).trans (decide_eq_false (by omega))
    · exact (eq_eval (env := env) (s := .lit (3 * 2 ^ s / 4)) rfl (s' := v 60) g60 (by omega) (by omega)).trans (decide_eq_false (by omega))

/-- Where the turn of a loop without a product is, as its ghost `61` has it, `o` the offset that a sparse step's code adds. -/
@[expose] def px (b1 : BitVec 64 × Nat) (z : Bool) (B o x : Nat) : BitVec 64 := if z then BitVec.ofNat 64 x else b1.1 + BitVec.ofNat 64 (8 * B + o + x)

omit C0 h in
theorem px_al {X : Cut2} (sX : Shape (L (pd b)) [] [(57, 8 * n), (59, 8 * n)] X) {m' : MachineData} {o : Nat} (hP : Pl2 b1 B (3 * 2 ^ s) u g) (hQ : Q g) (e61 : g 61 = px b1 z B o (8 * u))
    (hal : X.aliases = if z then half2 (v 61) 0 else [(v 61, 22, (o : Int)), (addS (v 61) (v 86), 23, (o : Int))]) :
    ∀ q ∈ X.aliases, q.1.eval (X.envAt k g m') = (X.envAt k g m').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  rw [hal]
  cases z with
  | true =>
    have e61 : g 61 = BitVec.ofNat 64 (8 * u) := e61
    exact halfAl sX (o := 0) hP (Eq.trans (addP (j := 56) (s' := v 61) (hB.q56 _ hQ) e61) (by congr 2; omega)) (Eq.trans (addP (j := 58) (s' := v 61) (hB.q58 _ hQ) e61) (by congr 2; omega))
  | false =>
    have e61 : g 61 = b1.1 + BitVec.ofNat 64 (8 * B + o + 8 * u) := e61
    exact halfAl sX (o := o) hP (Eq.trans (show (v 61).eval _ = _ from e61) (by congr 2; omega)) (Eq.trans (addP (j := 61) (s' := v 86) e61 (hB.q86 _ hQ rfl)) (by congr 2; omega))

omit C0 h hB in
theorem px_next {o x n : Nat} (e : env.vars 61 = px b1 z B o x) : (lp (v 61) n).eval env = px b1 z B o (x + n) := by
  show BinOp.apply .add .W64 (env.vars 61) (BitVec.ofNat 64 n) = _
  rw [add64, e]
  cases z <;> simp only [px, Bool.false_eq_true, ite_true, ite_false]
  · rw [add_ofNat_add, Nat.add_assoc _ x]
  · rw [← BitVec.ofNat_add]

/-- **The loop without a product**, `u` elements of each half done. -/
theorem xorLoop (h0 : t = 0) : ∀ r u g st, u + r + 1 = 2 ^ s →
    AT2 A D c m S k b b1 b2 b3 d (cX z s (pd b)) (fun g d ↦ (Q g ∧ Pl2 b1 B (3 * 2 ^ s) (3 * u) g ∧ g 60 = BitVec.ofNat 64 (2 ^ s - u) ∧ g 61 = px b1 z B 16 (8 * (3 * u))) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (3 * u) d) g st →
    Eventually tr (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
  have hle := hB.le
  subst h0
  have hX : Shape (L (pd b)) [] [(57, 8 * 3), (59, 8 * 3)] (cX z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  intro r
  induction r with
  | zero | succ r ih =>
    intro u g st hu hA
    obtain ⟨⟨hQ, hP, g60, g61⟩, hR, hT⟩ := hA.p.p
    have hO := pl2Own h hP (n := 3) (by decide) (by omega) hle
    let env := (cX z s (pd b)).envAt k g st.data
    have hload := fun l hl ↦ loadB (k := k) (st := st) hX hP (n := 3) (by omega) hle hT (l := l) hl
    have e60 : (subS (v 60) (.lit 1)).eval env = BitVec.ofNat 64 (2 ^ s - (u + 1)) := Eq.trans (sub_eval (env := env) (s := v 60) (x := 2 ^ s - u) g60 (y := 1) rfl (by omega) (by omega)) (by rw [Nat.sub_sub])
    have cm : more60.eval env = !decide (2 ^ s - (u + 1) = 0) := congrArg (!·) (eq_eval (env := env) e60 (s' := .lit 0) (y := 0) rfl (by omega) (by decide))
    have lim22 : ∀ r ∈ [(22, 0, 24)], ∀ b' n', ((cX z s (pd b)).regions g)[r.1]? = some (b', n') → r.2.2 ≤ n' := fun r hr ↦ limB hX r (List.mem_cons.2 (.inl (List.mem_singleton.1 hr)))
    have turn := fun {SS : SState} {st' : MachineState} (hm : Match env SS st'.data) (h4 : xS SS = true) hk ↦ turnB (lim := [(22, 0, 24)]) (f2 := fun _ ↦ .lit 0) h hX hP (n := 3) (by decide) (by omega) hle hT hm h4
      (fun l hl ↦ by
        obtain ⟨l1, l2⟩ := hload l hl
        show BinOp.apply .xor .W64 _ _ = _
        rw [xor64, l1, l2]
        exact (bw_next (by omega) (by omega)).1.symm)
      (.inr ⟨rfl, fun l hl ↦ (bw_next0 (by omega) (by omega)).2⟩) hk
    refine C0.run hX hA (by simp) hO (kX b z s hB.hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;>
        obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck <;> have c1 := cm.symm.trans c1
    · first
      | (exfalso; simp at c1; omega)
      | have q57 : (Sym.ptr 22 24).eval env = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * (u + 1))) := by
          exact Eq.trans (ptrB (o := 24) (m' := st.data) hX hP).1 (by congr 2)
        have q59 : (Sym.ptr 23 24).eval env = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + 3 * (u + 1))) := by
          exact Eq.trans (ptrB (o := 24) (m' := st.data) hX hP).2 (by congr 2)
        let g' := gOf [(57, .ptr 22 24), (59, .ptr 23 24), (60, subS (v 60) (.lit 1)), (61, lp (v 61) 24)] env
        have hQ' : Q g' := hB.st g _ (fun i _ h1 h2 h3 h4 _ _ ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4])) hQ
        have hP' : Pl2 b1 B (3 * 2 ^ s) (3 * (u + 1)) g' := ⟨q57, q59⟩
        have e61 : g' 61 = px b1 z B 16 (8 * (3 * (u + 1))) := Eq.trans (px_next (env := env) g61) (by rw [show 8 * (3 * u) + 24 = 8 * (3 * (u + 1)) by omega])
        exact Exists.elim (C0.to hA hX hO hX hm hpc h3 lim22 (by simp) (pl2Own h hP' (n := 3) (by decide) (by omega) hle) (px_al hB hX hP' hQ' e61 (by cases z <;> rfl)) (fun _ hq ↦ by
            rw [show (cX z s (pd b)).bounds = [] by cases z <;> rfl] at hq; cases hq) fun hk ↦
          ⟨⟨hQ', hP', e60, e61⟩, hB.mem _ _ (turn hm h4 hk).2 hR, (turn hm h4 hk).1⟩) fun g'' h' ↦ ih (u + 1) g'' st' (by omega) h'
    · have c1 : 2 ^ s - (u + 1) = 0 := by simpa using c1
      exact .done _ (goZ C0 hB hA hX hO hm hpc h3 lim22 hQ fun hk ↦ ⟨hB.mem _ _ (turn hm h4 hk).2 hR, by have := (turn hm h4 hk).1; rwa [show 3 * u + 3 = 3 * 2 ^ s by omega] at this⟩)

/-- **Its vector form**, `u` turns of four elements done. -/
theorem vecLoop (h0 : t = 0) (h5 : 5 ≤ s) : ∀ r u g st, 4 * (u + r + 1) = 2 ^ s →
    AT2 A D c m S k b b1 b2 b3 d (cV z s (pd b)) (fun g d ↦ (Q g ∧ Pl2 b1 B (3 * 2 ^ s) (12 * u) g ∧ g 60 = BitVec.ofNat 64 (2 ^ s - 4 * u) ∧ g 61 = px b1 z B 0 (8 * (12 * u))) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) (12 * u) d) g st →
    Eventually tr (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
  have hle := hB.le
  subst h0
  have hX : Shape (L (pd b)) [] [(57, 8 * 12), (59, 8 * 12)] (cV z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  intro r
  induction r with
  | zero | succ r ih =>
    intro u g st hu hA
    obtain ⟨⟨hQ, hP, g60, g61⟩, hR, hT⟩ := hA.p.p
    have hO := pl2Own h hP (n := 12) (by decide) (by omega) hle
    let env := (cV z s (pd b)).envAt k g st.data
    have hload := fun l hl ↦ loadB (k := k) (st := st) hX hP (n := 12) (by omega) hle hT (l := l) hl
    have e60 : (addS (.lit (2 ^ 64 - 4)) (v 60)).eval env = BitVec.ofNat 64 (2 ^ s - 4 * (u + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 4)) (g 60) = _
      rw [add64, g60, show 2 ^ s - 4 * u = (2 ^ s - 4 * (u + 1)) + 4 by omega, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 (2 ^ 64 - 4) = 0 by decide]; exact BitVec.add_zero _
    have cm : more4.eval env = !decide (2 ^ s - 4 * (u + 1) = 0) := congrArg (!·) (eq_eval (env := env) e60 (s' := .lit 0) (y := 0) rfl (by omega) (by decide))
    have lim22 : ∀ r ∈ [(22, 0, 96)], ∀ b' n', ((cV z s (pd b)).regions g)[r.1]? = some (b', n') → r.2.2 ≤ n' := fun r hr ↦ limB hX r (List.mem_cons.2 (.inl (List.mem_singleton.1 hr)))
    have turn := fun {SS : SState} {st' : MachineState} (hm : Match env SS st'.data) (h4 : xS12 SS = true) hk ↦ turnB (lim := [(22, 0, 96)]) (f2 := fun _ ↦ .lit 0) h hX hP (n := 12) (by decide) (by omega) hle hT hm h4
      (fun l hl ↦ by
        obtain ⟨l1, l2⟩ := hload l hl
        show BinOp.apply .xor .W64 _ _ = _
        rw [xor64, l1, l2]
        exact (bw_next (by omega) (by omega)).1.symm)
      (.inr ⟨rfl, fun l hl ↦ (bw_next0 (by omega) (by omega)).2⟩) hk
    refine C0.run hX hA (by simp) hO (kV b z s hB.hs h5) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;>
        obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck <;> have c1 := cm.symm.trans c1
    · first
      | (exfalso; simp at c1; omega)
      | have q57 : (Sym.ptr 22 96).eval env = b1.1 + BitVec.ofNat 64 (8 * (B + 12 * (u + 1))) := by
          exact Eq.trans (ptrB (o := 96) (m' := st.data) hX hP).1 (by congr 2)
        have q59 : (Sym.ptr 23 96).eval env = b1.1 + BitVec.ofNat 64 (8 * (B + 3 * 2 ^ s + 12 * (u + 1))) := by
          exact Eq.trans (ptrB (o := 96) (m' := st.data) hX hP).2 (by congr 2)
        let g' := gOf [(57, .ptr 22 96), (59, .ptr 23 96), (60, addS (.lit (2 ^ 64 - 4)) (v 60)), (61, lp (v 61) 96)] env
        have hQ' : Q g' := hB.st g _ (fun i _ h1 h2 h3 h4 _ _ ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4])) hQ
        have hP' : Pl2 b1 B (3 * 2 ^ s) (12 * (u + 1)) g' := ⟨q57, q59⟩
        have e61 : g' 61 = px b1 z B 0 (8 * (12 * (u + 1))) := Eq.trans (px_next (env := env) g61) (by rw [show 8 * (12 * u) + 96 = 8 * (12 * (u + 1)) by omega])
        exact Exists.elim (C0.to hA hX hO hX hm hpc h3 lim22 (by simp) (pl2Own h hP' (n := 12) (by decide) (by omega) hle) (px_al hB hX hP' hQ' e61 (by cases z <;> rfl)) (fun _ hq ↦ by
            rw [show (cV z s (pd b)).bounds = [] by cases z <;> rfl] at hq; cases hq) fun hk ↦
          ⟨⟨hQ', hP', e60, e61⟩, hB.mem _ _ (turn hm h4 hk).2 hR, (turn hm h4 hk).1⟩) fun g'' h' ↦ ih (u + 1) g'' st' (by omega) h'
    · have c1 : 2 ^ s - 4 * (u + 1) = 0 := by simpa using c1
      exact .done _ (goZ C0 hB hA hX hO hm hpc h3 lim22 hQ fun hk ↦ ⟨hB.mem _ _ (turn hm h4 hk).2 hR, by have := (turn hm h4 hk).1; rwa [show 12 * u + 12 = 3 * 2 ^ s by omega] at this⟩)

end

end

end

end ProverX64V3Clmul.Whir.FillStrips
