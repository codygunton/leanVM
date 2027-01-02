module

public import ProverX64V3Clmul.Whir.FillStrips.Tail
public import ProverX64V3Clmul.Whir.FillStrips.Twiddle

/-!
# The sparse transform's first pass: a block of a step

- `Nm`, `stS`, `dnS`: values of ghosts as places, and a step's numbers. `Stp`, `Blk`: the ghosts of a step and of a block.
- `fromW`: **from the block's twiddle to its end**, by one of the loops. `toW`: the twiddle, from the tables or, for a block from `2^24` on, from the step's row.
- `blockRun`: **a block**, from its start.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_off)

public section

variable [Host] {x : Fx} {L : Lay} {k : Nat} {A B : Cut2} {rx : List (Nat × Nat)} {G : Nat → BitVec 64} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The same state at a cut with more bytes that the call only reads.** -/
theorem addRx (h : Ok L.F x) (hC : ConOk x L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hsA : Shape L [] [] A) (hsB : Shape L rx [] B) (hi : B.i = A.i)
    (hx : ∀ p ∈ rx, Reg x.Fix (g p.1) p.2) (hl : ∀ p ∈ B.labels, (B.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hr : ∀ p ∈ B.regs, st.data.regs.get64 p.1 = p.2.eval (B.envAt k g st.data))
    (hw : ∀ w ∈ B.words, ∀ i < w.n, st.data.dmem.get? ((B.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (B.envAt k g st.data)) i))
    (ha : B.aliases = []) (hv : B.vregs = []) (hb : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st.data)).toNat < q.2) : At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P) g st := by
  have hP := hA.p
  have hf := hA.fixed
  have hrsp := h.rsp
  have hfb := h.fb hf
  have hreg : Regs x L rx [] g := regs_of hC hP.con hx ⟨by simp, .nil⟩
  have hfr := hreg.fresh h hf hsB (d := st.data) (fun q hq ↦ by rw [hP.fix q hq]; exact h.fixMap q hq) hP.map
  have frame : ∀ {r bb n}, (B.regions g)[r]? = some (bb, n) → r < 1 → bb = g 17 ∧ n = L.F + 8 ∧ r = 0 := fun {r bb n} hb hr ↦ by
    rcases hsB.regions hb with ⟨h0, -, -, h1, h2⟩ | ⟨h0, -⟩ | ⟨i, p, -, -, -, h0, -⟩
    · exact ⟨h1, h2, h0⟩
    · omega
    · cases h0
  have b0 : ∀ {Y : Cut2} {rx' own' : List (Nat × Nat)} (_ : Shape L rx' own' Y), (Y.regions g)[0]? = some (g 17, L.F + 8) := fun hs ↦ by rw [Cut.regions_get, hs.rs]; rfl
  refine ⟨by rw [hi]; exact hA.pc, hf, ⟨fun r bb n hb ↦ ?_, fun r bb n hb i hi ↦ ?_, fun r r' bb bb' n n' hro hne hb hb' ↦ ?_⟩,
    Cut2.match_of hr hw hl (fun p hp ↦ by rw [ha] at hp; cases hp) (fun p hp ↦ by rw [hv] at hp; cases hp) hb, hA.kept, fun q hq ↦ hA.frame q fun hn ↦ hq ?_,
    fun r bb n hb hbo i hi ho ↦ ?_, fun r hr ↦ (by rw [hsB.born] at hr; cases hr), hP⟩
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr; omega
    · exact (hfr r (by omega) bb n hb).2.1
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr; exact hA.kept _ (h.frameMap hf hi)
    · exact (hfr r (by omega) bb n hb).1 i hi
  · by_cases hr : r < 1
    · obtain ⟨-, -, rfl⟩ := frame hb hr
      have := (hfr r' (by omega) bb' n' hb').2.2.1 0 bb n hne hb (.inr hro)
      unfold Apart at this; omega
    · have := (hfr r (by omega) bb n hb).2.2.1 r' bb' n' (Ne.symm hne) hb' (.inl hro)
      unfold Apart at this; omega
  · refine hn.imp_left fun ⟨p, hp, bb, n, hb, h1⟩ ↦ ⟨p, by rw [hsB.dirty]; rwa [hsA.dirty] at hp, bb, n, ?_, h1⟩
    rw [hsA.dirty, List.mem_singleton] at hp
    subst hp
    exact (b0 hsB).trans ((b0 hsA).symm.trans hb)
  · by_cases hr : r < 1
    · obtain ⟨rfl, rfl, -⟩ := frame hb hr
      have h1 := h.frameB hf hi
      rcases ho with ho | ⟨-, ho⟩
      · exact (h.off _ h1.1).2 ho
      · rw [h1.2] at ho; omega
    · exact (hfr r (by omega) bb n hb).2.2.2.1 hbo i hi ho

end

end ProverX64V3Clmul.Whir.FnWalk

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 xor64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw bw bw_zero mulS_eval shrS_eval)

@[expose] public section

/-- **Values of ghosts** as places: of a ghost, a base and a number. -/
def Nm (l : List (Nat × Nat × Nat)) (g : Nat → BitVec 64) : Prop := ∀ q ∈ l, g q.1 = place g (q.2.1, BitVec.ofNat 64 q.2.2)

/-- The numbers of step `s` that all its blocks share. -/
def stS (z : Bool) (D s : Nat) : List (Nat × Nat × Nat) :=
  let n := D - 1 - s; let c := FillStrips.cnt n; let t := 8 * (s * D - s * (s - 1) / 2 + 1)
  [(70, 41, t), (71, 41, t + 8 * n), (73, 42, 6144 * s), (74, 41, t + 96), (75, 41, t + 8 * (n / 16 * 16)), (76, 41, t + 8 * (n / 4 * 4)), (77, 0, c / 4 * 4),
    (79, 0, c / 16 * 16), (88, 0, c), (89, 0, 8 * n + 2 ^ 64 - 8), (91, 0, 0)] ++
    if z then [(100, 0, c / 4 * 4), (101, 0, c / 16 * 16), (102, 41, t)] else [(90, 0, n), (86, 0, 24 * 2 ^ s)]
/-- Those that a dense step counts on, `s0` the first dense step. -/
def dnS (D s0 s : Nat) : List (Nat × Nat × Nat) := (98, 0, D - s) :: (99, 0, D - 1 - s) :: deG D s0 s

/-- **The ghosts of step `s`.** -/
structure Stp (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w : Nat) (z : Bool) (s0 s : Nat) (g : Nat → BitVec 64) : Prop extends Bk D c b1 b2 b3 w g where
  nm : Nm (stS z D.dim s) g
  g72 : g 72 = BitVec.ofNat 64 (w <<< 10 / 2 ^ (s + 1))
  dn : z = true → Nm (dnS D.dim s0 s) g

/-- **The ghosts of block `j`**, `a` and `a'` the place of its number and what the loop over the blocks compares it with. -/
structure Blk (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w : Nat) (z : Bool) (s0 s j : Nat) (a a' : BitVec 64) (g : Nat → BitVec 64) : Prop extends Stp D c b1 b2 b3 w z s0 s g where
  g56 : g 56 = b1.1 + BitVec.ofNat 64 (8 * (3 * (2 * j * 2 ^ s)))
  g58 : g 58 = b1.1 + BitVec.ofNat 64 (8 * (3 * (2 * j * 2 ^ s) + 3 * 2 ^ s))
  g67 : g 67 = a
  g68 : g 68 = a'
  g92 : z = false → g 92 = BitVec.ofNat 64 (3 * (2 * j * 2 ^ s))

/-- The rest of memory, which the steps keep: the strips of the windows before, and `n` words of `blocks`. -/
def Rst (A : FillAt) (D : FillData) (c : Claim) (b3 : BitVec 64 × Nat) (w : Nat) (f : Nat → BitVec 64) (n : Nat) (d : DataMem) : Prop := Kd A D c w d ∧ WA b3.1 f n d

/-- The number of block `j` in its layer. -/
abbrev bn (w s j : Nat) : Nat := w <<< 10 / 2 ^ (s + 1) + j

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b z : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s s0 j n : Nat} {g g' : Nat → BitVec 64}
  {a a' : BitVec 64} {f : Nat → BitVec 64} {w0 : Nat → BitVec 64}

theorem Nm.of {l : List (Nat × Nat × Nat)} (h : Nm l g) (e : ∀ q ∈ l, g' q.1 = g q.1 ∧ g' q.2.1 = g q.2.1) : Nm l g' := fun q hq ↦ by
  obtain ⟨h1, h2⟩ := e q hq
  rw [h1, h q hq]; unfold place; rw [h2]

/-- The ghosts of a step that no block changes. -/
theorem Stp.of (h : Stp D c b1 b2 b3 w z s0 s g) (e : ∀ i < 110, ¬ (56 ≤ i ∧ i < 70) → i ≠ 78 → ¬ (80 ≤ i ∧ i < 86) → i ≠ 92 → g' i = g i) : Stp D c b1 b2 b3 w z s0 s g' := by
  have st : ∀ q ∈ stS z D.dim s, (q.1 < 110 ∧ ¬ (56 ≤ q.1 ∧ q.1 < 70) ∧ q.1 ≠ 78 ∧ ¬ (80 ≤ q.1 ∧ q.1 < 86) ∧ q.1 ≠ 92) ∧ q.2.1 < 50 := by cases z <;> simp [stS]
  have dt : ∀ q ∈ dnS D.dim s0 s, (q.1 < 110 ∧ ¬ (56 ≤ q.1 ∧ q.1 < 70) ∧ q.1 ≠ 78 ∧ ¬ (80 ≤ q.1 ∧ q.1 < 86) ∧ q.1 ≠ 92) ∧ q.2.1 < 50 := by simp [dnS, deG]
  have e50 : ∀ i < 56, g' i = g i := fun i hi ↦ e i (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨h.toBk.of fun i hi ↦ e50 i (by omega), h.nm.of fun q hq ↦ have ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := st q hq; ⟨e _ h1 h2 h3 h4 h5, e50 _ (by omega)⟩,
    (e 72 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.g72,
    fun hz ↦ (h.dn hz).of fun q hq ↦ have ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := dt q hq; ⟨e _ h1 h2 h3 h4 h5, e50 _ (by omega)⟩⟩

theorem Blk.of (h : Blk D c b1 b2 b3 w z s0 s j a a' g) (e : ∀ i < 110, i ≠ 57 → i ≠ 59 → i ≠ 60 → i ≠ 61 → i ≠ 78 → ¬ (80 ≤ i ∧ i < 86) → i ≠ 69 → g' i = g i) : Blk D c b1 b2 b3 w z s0 s j a a' g' :=
  have e' := fun i (h1 : i < 110 ∧ i ≠ 57 ∧ i ≠ 59 ∧ i ≠ 60 ∧ i ≠ 61 ∧ i ≠ 78 ∧ ¬ (80 ≤ i ∧ i < 86) ∧ i ≠ 69) ↦ e i h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2
  ⟨h.toStp.of fun i h1 h2 h3 h4 _ ↦ e' i (by omega), (e' 56 (by decide)).trans h.g56, (e' 58 (by decide)).trans h.g58, (e' 67 (by decide)).trans h.g67, (e' 68 (by decide)).trans h.g68,
    fun hz ↦ (e' 92 (by decide)).trans (h.g92 hz)⟩

/-- The sizes of a block. -/
theorem blk_le (hs : s < 10) (hj : j < 2 ^ (9 - s)) : 3 * (2 * j * 2 ^ s) + 2 * (3 * 2 ^ s) ≤ 3072 := by
  have h1 : (j + 1) * 2 ^ (s + 1) ≤ 1024 := (Nat.mul_le_mul_right _ hj).trans (by rw [← Nat.pow_add, show 9 - s + (s + 1) = 10 by omega])
  rw [Nat.pow_succ] at h1
  have e1 : (j + 1) * (2 ^ s * 2) = 2 * j * 2 ^ s + 2 * 2 ^ s := by ring
  omega

section
variable [Kraken.Labels]

/-- **A block of the loops.** -/
theorem Hd.bc (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) (hj : j < 2 ^ (9 - s)) (hn : n ≤ cnt' D w) (t : BitVec 64) :
    BC A D c b1 b3 z s (3 * (2 * j * 2 ^ s)) t (fun g ↦ Blk D c b1 b2 b3 w z s0 s j a a' g ∧ g 78 = t) (Rst A D c b3 w f n) where
  st := fun g g' e h ↦ ⟨h.1.of fun i h1 h2 h3 h4 h5 _ h7 _ ↦ e i h1 h2 h3 h4 h5 (by omega) (by omega), (e 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.2⟩
  q56 := fun g h ↦ h.1.g56
  q58 := fun g h ↦ h.1.g58
  q78 := fun g h ↦ h.2
  q86 := fun g h hz ↦ by subst hz; exact (h.1.nm (86, 0, 24 * 2 ^ s) (by simp [stS])).trans (place0 _ _)
  q50 := fun g h ↦ h.1.g50
  q92 := fun g h hz ↦ h.1.g92 hz
  mem := fun d0 d' e hR ↦ ⟨hR.1.of h.clm (Nat.le_of_lt h.lt) fun q hq ↦ e q (.inl hq), wa_keep hR.2 (h.sg.blk b3 (by simp)).1 (by have := h.z3; omega) fun q hq ↦ e q (.inr hq)⟩
  le := blk_le hs hj
  hs := hs

end

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st st' : MachineState} {env : Env} {B : Nat} {t : BitVec 64} {Q : (Nat → BitVec 64) → Prop} {R0 : DataMem → Prop}
variable (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b)
include hp h hb

/-- **From the block's twiddle to its end.** -/
theorem fromW (hS : 1136 + rt.budget ≤ S) (hB : BC A D c b1 b3 z s B t Q R0) (hA : AT2 A D c m S k b b1 b2 b3 d (cW z s (pd b)) (fun g d ↦ Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) 0 d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have hle := hB.le
  have z1 := h.z1
  have N1 := (h.sg.blk b1 (by simp)).1
  have sW : Shape (L (pd b)) [] [] (cW z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have sX : Shape (L (pd b)) [] [(57, 8 * 3), (59, 8 * 3)] (cX z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hp2 := Nat.two_pow_pos s
  obtain ⟨hQ, hR, hT⟩ := hA.p.p
  have keepM : ∀ {env : Env} {d0 d' : DataMem}, R0 d0 → DW b1 (bw w0 t B (3 * 2 ^ s) 0) d0 → (∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) → BM R0 b1 w0 t B (3 * 2 ^ s) 0 d' := fun hR hT hk ↦
    have ks := keep0 h hk
    ⟨hB.mem _ _ (fun q hq ↦ ks q (hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩)) hR, wa_keep hT N1 (by omega) fun q hq ↦ ks q (.inr ⟨b1, by simp, hq⟩)⟩
  have hz : noMul.eval ((cW z s (pd b)).envAt k g st.data) = decide (t = 0) := by rw [← hB.q78 g hQ]; exact zero_eval
  have qst : ∀ {g : Nat → BitVec 64} {env : Env} {σ : List (Nat × Sym)}, Q g → (σ.all fun q ↦ q.1 == 57 || q.1 == 59 || q.1 == 60 || q.1 == 61) = true → env.vars = g → Q (gOf σ env) := fun {g env σ} hQ hσ hv ↦ hB.st g _ (fun i _ h1 h2 h3 h4 _ _ ↦ by
    subst hv
    refine ChunkWalk.gOf_none ?_
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      rw [List.all_cons, Bool.and_eq_true] at hσ
      have h3 : (i == q.1) = false := by
        have := hσ.1
        simp only [Bool.or_eq_true, beq_iff_eq] at this
        simp; omega
      rw [List.lookup_cons, h3]; exact ih hσ.2) hQ
  have pl0 : ∀ {g g' : Nat → BitVec 64}, Q g → g' 57 = g 56 → g' 59 = g 58 → Pl2 b1 B (3 * 2 ^ s) 0 g' := fun {g _} hQ e1 e2 ↦ ⟨e1.trans (hB.q56 g hQ), e2.trans (hB.q58 g hQ)⟩
  have s92 : z = false → ∀ {g : Nat → BitVec 64}, Q g → ∀ env : Env, env.vars = g → (addS (lp (v 50) 16) (shlS (v 92) 3)).eval env = b1.1 + BitVec.ofNat 64 (8 * B + 16 + 0) := fun hz {g} hQ env hv ↦ by
    have e1 := shl_eval (env := env) (s := v 92) (x := B) (n := 3) ((congrFun hv 92).trans (hB.q92 g hQ hz)) (by decide) (by omega)
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 50) (BitVec.ofNat 64 16)) _ = _
    rw [add64, add64, e1, congrFun hv 50, hB.q50 g hQ, add_ofNat_add]; congr 2; omega
  -- to the loop without a product
  have goX : t = 0 → ∀ {Y : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState} {σ : List (Nat × Sym)} {SS : SState} {st' : MachineState}, AT2 A D c m S k b b1 b2 b3 d Y P g st → Shape (L (pd b)) [] [] Y →
      Match (Y.envAt k g st.data) SS st'.data → st'.pc = Host.addrOf (k + (cX z s (pd b)).i) → edge (L (pd b)) σ Y (cX z s (pd b)) SS [] = true → Q (gOf σ (Y.envAt k g st.data)) → Pl2 b1 B (3 * 2 ^ s) 0 (gOf σ (Y.envAt k g st.data)) →
      gOf σ (Y.envAt k g st.data) 60 = BitVec.ofNat 64 (2 ^ s) → gOf σ (Y.envAt k g st.data) 61 = px b1 z B 16 0 → BM R0 b1 w0 t B (3 * 2 ^ s) 0 st.data.dmem →
      Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st' := fun h0 {Y P g st σ SS st'} hA sY hm hpc hck q1 q2 q3 q4 q5 ↦
    Exists.elim (C0.to hA sY noOwn sX hm hpc hck (by simp) (by simp) (pl2Own h q2 (n := 3) (by decide) (by omega) hle) (px_al hB sX (u := 0) q2 q1 q4 (by cases z <;> rfl)) (fun _ hq ↦ by
      rw [show (cX z s (pd b)).bounds = [] by cases z <;> rfl] at hq; cases hq) fun hk ↦ ⟨⟨q1, q2, q3, q4⟩, keepM q5.1 q5.2 hk⟩) fun g' h' ↦ xorLoop C0 h hB h0 (2 ^ s - 1) 0 g' st' (by omega) h'
  have goO : 5 ≤ s → t = 0 → ∀ {g : Nat → BitVec 64} {st : MachineState}, AT2 A D c m S k b b1 b2 b3 d (cO z s (pd b)) (fun g d ↦ Q g ∧ BM R0 b1 w0 t B (3 * 2 ^ s) 0 d) g st →
      Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st := by
    intro h5 h0 g st hA
    obtain ⟨hQ, hM⟩ := hA.p.p
    have sO : Shape (L (pd b)) [] [] (cO z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have sV : Shape (L (pd b)) [] [(57, 8 * 12), (59, 8 * 12)] (cV z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have e32 : 2 ^ s = 32 * 2 ^ (s - 5) := by rw [show 32 = 2 ^ 5 from rfl, ← Nat.pow_add]; congr 1; omega
    have h32 := Nat.two_pow_pos (s - 5)
    have goV : ∀ {σ : List (Nat × Sym)} {SS : SState} {st' : MachineState}, Match ((cO z s (pd b)).envAt k g st.data) SS st'.data → st'.pc = Host.addrOf (k + (cV z s (pd b)).i) →
        edge (L (pd b)) σ (cO z s (pd b)) (cV z s (pd b)) SS [] = true → Q (gOf σ ((cO z s (pd b)).envAt k g st.data)) → Pl2 b1 B (3 * 2 ^ s) 0 (gOf σ ((cO z s (pd b)).envAt k g st.data)) →
        gOf σ ((cO z s (pd b)).envAt k g st.data) 60 = BitVec.ofNat 64 (2 ^ s) → gOf σ ((cO z s (pd b)).envAt k g st.data) 61 = px b1 z B 0 0 →
        Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s B t Q R0 w0) st' := fun {σ SS st'} hm hpc hck q1 q2 q3 q4 ↦
      Exists.elim (C0.to hA sO noOwn sV hm hpc hck (by simp) (by simp) (pl2Own h q2 (n := 12) (by decide) (by omega) hle) (px_al hB sV (u := 0) q2 q1 q4 (by cases z <;> rfl)) (fun _ hq ↦ by
        rw [show (cV z s (pd b)).bounds = [] by cases z <;> rfl] at hq; cases hq) fun hk ↦ ⟨⟨q1, q2, q3, q4⟩, keepM hM.1 hM.2 hk⟩) fun g' h' ↦ vecLoop C0 h hB h0 h5 (2 ^ s / 4 - 1) 0 g' st' (by omega) h'
    refine C0.run sO hA (by simp) noOwn (kO b z s hB.hs h5) trivial ?_
    cases z
    · refine ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;> have hck := ((Bool.and_eq_true _ _).mp hck).1
      · exact goX h0 hA sO hm hpc hck (qst hQ rfl rfl) (pl0 hQ rfl rfl) rfl (s92 rfl hQ _ rfl) hM
      · exact goV hm hpc hck (qst hQ rfl rfl) (pl0 hQ rfl rfl) rfl (hB.q56 _ hQ)
    · refine ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;> have hck := ((Bool.and_eq_true _ _).mp hck).1
      · exact goX h0 hA sO hm hpc hck (qst hQ rfl rfl) (pl0 hQ rfl rfl) rfl rfl hM
      · exact goV hm hpc hck (qst hQ rfl rfl) (pl0 hQ rfl rfl) rfl rfl
  refine C0.run sW hA (by simp) noOwn (kW b z s hB.hs) trivial (.app ?_ ⟨?_, trivial⟩)
  · by_cases h5 : 5 ≤ s
    · rw [ite_eq_left (show Nat.ble 5 s = true from Nat.ble_eq.mpr h5)]
      refine ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
      exact Exists.elim (C0.to (own := []) hA sW noOwn (show Shape (L (pd b)) [] [] (cO z s (pd b)) by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
        (fun _ hq ↦ by rw [show (cO z s (pd b)).aliases = [] by cases z <;> rfl] at hq; cases hq) (fun _ hq ↦ by rw [show (cO z s (pd b)).bounds = [] by cases z <;> rfl] at hq; cases hq)
        fun hk ↦ ⟨qst hQ rfl rfl, keepM hR hT hk⟩) fun g' h' ↦ goO h5 (of_decide_eq_true (hz.symm.trans c1)) h'
    · rw [ite_eq_right (show ¬ Nat.ble 5 s = true from fun e ↦ h5 (Nat.ble_eq.mp e))]
      cases z
      · refine ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
        exact goX (of_decide_eq_true (hz.symm.trans c1)) hA sW hm hpc ((Bool.and_eq_true _ _).mp hck).1 (qst hQ rfl rfl) (pl0 hQ rfl rfl) rfl (s92 rfl hQ _ rfl) ⟨hR, hT⟩
      · refine ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
        exact goX (of_decide_eq_true (hz.symm.trans c1)) hA sW hm hpc ((Bool.and_eq_true _ _).mp hck).1 (qst hQ rfl rfl) (pl0 hQ rfl rfl) rfl rfl ⟨hR, hT⟩
  · by_cases h0 : s = 0
    · rw [ite_eq_left h0]
      subst h0
      refine ⟨by cases z <;> rfl, fun _ SS st' hm hck hpc ↦ ?_⟩
      exact toTail hp h hb hS hB (by decide) hA sW noOwn hm hpc (cs := [(noMul, false)]) (lim := []) (y := fun _ ↦ true) hck (by simp) hQ fun hk ↦ keepM hR hT hk
    · rw [ite_eq_right h0]
      refine ⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩
      have sM : Shape (L (pd b)) [] [(57, 8 * 4), (59, 8 * 4)] (cM z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have h2 : 2 * 2 ^ (s - 1) = 2 ^ s := by rw [← Nat.pow_succ']; congr 1; omega
      have h2' := Nat.two_pow_pos (s - 1)
      have q1 : Q (gOf σM ((cW z s (pd b)).envAt k g st.data)) := qst hQ rfl rfl
      have q2 := pl0 (g' := gOf σM ((cW z s (pd b)).envAt k g st.data)) hQ rfl rfl
      have m8 : ∀ X : Cut2, ∀ m', (mulS (v 61) (.lit 8)).eval (X.envAt k (gOf σM ((cW z s (pd b)).envAt k g st.data)) m') = BitVec.ofNat 64 (0 * 8) := fun _ _ ↦ mulS_eval (q := v 61) rfl
      refine Exists.elim (C0.to hA sW noOwn sM hm (hpc.trans (by rfl)) ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (pl2Own h q2 (n := 4) (by decide) (by omega) hle)
        (P' := fun g d ↦ (Q g ∧ Pl2 b1 B (3 * 2 ^ s) 0 g ∧ g 60 = BitVec.ofNat 64 0 ∧ g 61 = BitVec.ofNat 64 0) ∧ BM R0 b1 w0 t B (3 * 2 ^ s) 0 d)
        ?_ (fBd h hb sM (fun j h1 h2 ↦ (ChunkWalk.gOf_low (N := 50) (by rfl) _ h2).trans (hA.p.con j h1 h2)) (hA.fixed.of_low fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by rfl) _ (by omega)))
        fun hk ↦ ⟨⟨q1, q2, rfl, rfl⟩, keepM hR hT hk⟩) fun g' h' ↦ ?_
      · exact halfAl (k := k) sM (m' := st'.data) (o := 0) q2 (Eq.trans (addP (j := 56) (hB.q56 _ q1) (m8 _ _)) (by congr 2)) (Eq.trans (addP (j := 58) (hB.q58 _ q1) (m8 _ _)) (by congr 2))
      · by_cases h1 : s = 1
        · exact tail1 hp h hb hS hB h1 h'
        · have e4 : 4 * 2 ^ (s - 2) = 2 ^ s := by rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
          have e5 := Nat.two_pow_pos (s - 2)
          exact mulLoop C0 h hb hB (by omega) (3 * 2 ^ s / 4 - 1) 0 g' st' (by omega) h'

end

end

end ProverX64V3Clmul.Whir.FillStrips
