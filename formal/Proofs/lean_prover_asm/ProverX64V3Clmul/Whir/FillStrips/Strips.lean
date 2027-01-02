module

public import ProverX64V3Clmul.Whir.FillStrips.AllSteps
public import ProverX64V3Clmul.Whir.FillStrips.Checks.Strips

/-!
# The sparse transform's first pass: a window's strips

- `slot`, `slot_inv`: the elements of `stage` that strip `cc` of window `w` is.
- `KS`: the strips of `stage` that are done. `KS.next`: one more, by a copy.
- `toF3`: **the two calls of `free`**, for `blocks` and `local`. `strips`: **the 64 copies**, to the next window.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 or64 add64 sub64 mul64 ofNat_inj load_word limb byte_toBytes byte_of_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut tw mulS_eval)

@[expose] public section

/-- The first element of strip `cc` of window `w` in `stage`. -/
def u0 (D : FillData) (w cc : Nat) : Nat := w / 2 ^ D.k * (2 ^ D.k * 1024) + (w % 2 ^ D.k + 2 ^ D.k * cc) * 16

/-- **The strips of the windows below `w`**, and the first `cc` of window `w`'s, are in `stage`. -/
def KS (A : FillAt) (D : FillData) (c : Claim) (w cc : Nat) (d : DataMem) : Prop :=
  ∀ u < 2 ^ D.dim, c.start ≤ D.winOf u → (D.winOf u < w ∨ (D.winOf u = w ∧ D.line u / 2 ^ D.k < cc)) → D.occ.getD (D.winOf u) false = true →
    ∀ o < 24, d.get? (A.stage + BitVec.ofNat 64 (24 * u + o)) = some ((D.new u).toBytes.getD o 0)

/-- **Before the copy of strip `cc`.** -/
structure GG (D : FillData) (c : Claim) (b1 : BitVec 64 × Nat) (w cc : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g59 : g 59 = b1.1 + BitVec.ofNat 64 (384 * cc)
  g104 : g 104 = BitVec.ofNat 64 (w / 2 ^ D.k)
  g105 : g 105 = BitVec.ofNat 64 (w % 2 ^ D.k)
  g106 : g 106 = BitVec.ofNat 64 (1024 - 16 * cc)
  g107 : g 107 = BitVec.ofNat 64 cc

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w cc u e n : Nat} {g g' : Nat → BitVec 64} {T : Array E}

theorem slot (hc : cc < 64) (he : e < 16) : D.winOf (u0 D w cc + e) = w ∧ D.line (u0 D w cc + e) / 2 ^ D.k = cc ∧ (u0 D w cc + e) % 16 = e := by
  have hK := Nat.two_pow_pos D.k
  have hr := Nat.mod_lt w hK
  have hw := Nat.div_add_mod w (2 ^ D.k)
  have hcK : 2 ^ D.k * cc + 2 ^ D.k ≤ 2 ^ D.k * 64 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
  unfold FillData.winOf FillData.line u0
  generalize 2 ^ D.k = K at *
  generalize w / K = q at *
  generalize w % K = r at *
  have hlt : (r + K * cc) * 16 + e < K * 1024 := by omega
  have e1 : (q * (K * 1024) + (r + K * cc) * 16 + e) / (K * 1024) = q := by
    rw [Nat.add_assoc, Nat.mul_comm q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt]; rfl
  have e2 : (q * (K * 1024) + (r + K * cc) * 16 + e) % (K * 1024) / 16 = r + K * cc := by
    rw [Nat.add_assoc, Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mul_comm]; exact hw
  · rw [e2, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [show q * (K * 1024) = 16 * (q * K * 64) by ring]; omega

theorem slot_inv (hw : D.winOf u = w) : u = u0 D w (D.line u / 2 ^ D.k) + u % 16 ∧ D.line u / 2 ^ D.k < 64 := by
  have hK := Nat.two_pow_pos D.k
  subst hw
  have h1 := Nat.div_add_mod u (2 ^ D.k * 1024)
  have h2 := Nat.mod_lt u (show 0 < 2 ^ D.k * 1024 by omega)
  have h3 := Nat.div_add_mod (D.line u) (2 ^ D.k)
  have h4 := Nat.mod_lt (D.line u) hK
  have hl : D.line u = u % (2 ^ D.k * 1024) / 16 := rfl
  unfold u0
  have e1 : D.winOf u / 2 ^ D.k = u / (2 ^ D.k * 1024) := by
    unfold FillData.winOf; rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt h4]; rfl
  have e2 : D.winOf u % 2 ^ D.k = D.line u % 2 ^ D.k := by
    unfold FillData.winOf; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
  rw [e1, e2, Nat.add_comm (D.line u % _), h3]
  have h5 : u % 16 = u % (2 ^ D.k * 1024) % 16 := by rw [show 2 ^ D.k * 1024 = 16 * (2 ^ D.k * 64) by ring, Nat.mod_mul_right_mod]
  refine ⟨?_, ?_⟩
  · rw [h5, hl, Nat.add_assoc, Nat.mul_comm (u / _), Nat.mul_comm (_ / 16) 16, Nat.div_add_mod, h1]
  · rw [Nat.div_lt_iff_lt_mul hK, hl, Nat.div_lt_iff_lt_mul (by decide)]; omega

theorem u0_lt (hw : w < D.wins) (hc : cc < 64) : u0 D w cc + 16 ≤ 2 ^ D.dim := by
  have hK := Nat.two_pow_pos D.k
  have hr := Nat.mod_lt w hK
  have hcK : 2 ^ D.k * cc + 2 ^ D.k ≤ 2 ^ D.k * 64 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
  have hq : w / 2 ^ D.k < 2 ^ D.R := by rw [Nat.div_lt_iff_lt_mul hK, ← Nat.pow_add]; exact hw
  have h1 : (w / 2 ^ D.k + 1) * (2 ^ D.k * 1024) ≤ 2 ^ D.R * (2 ^ D.k * 1024) := Nat.mul_le_mul_right _ hq
  have h2 : 2 ^ D.dim = 2 ^ D.R * (2 ^ D.k * 1024) := by show 2 ^ (D.R + D.k + 10) = _; rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [h2]; refine Nat.le_trans ?_ h1
  unfold u0; omega

theorem ks_zero (h : Kd A D c w d) : KS A D c w 0 d := fun u hu h1 h2 ↦ h u hu h1 (h2.elim id fun h ↦ absurd h.2 (Nat.not_lt_zero _))

theorem ks_all (h : KS A D c w 64 d) : Kd A D c (w + 1) d := fun u hu h1 h2 ↦ h u hu h1 (by
  by_cases h3 : D.winOf u = w
  · exact .inr ⟨h3, (slot_inv h3).2⟩
  · exact .inl (by omega))

/-- **One more strip**: its bytes are those of `data`, the others are kept. -/
theorem KS.next [Kraken.Labels] (h : Clm A D c m S) (hw : w < D.wins) (hc : cc < 64) {d' : DataMem} (hK : KS A D c w cc d) (hT : DW b1 (tw (D.win w)) d)
    (hwc : w < c.stop) (h1 : ∀ i < 384, d'.get? (A.stage + BitVec.ofNat 64 (24 * u0 D w cc) + BitVec.ofNat 64 i) = d.get? (b1.1 + BitVec.ofNat 64 (384 * cc) + BitVec.ofNat 64 i))
    (h2 : ∀ q, fillW A D c q → ¬ InRange (A.stage + BitVec.ofNat 64 (24 * u0 D w cc)) 384 q → d'.get? q = d.get? q) : KS A D c w (cc + 1) d' := by
  intro u hu s1 s2 ho o hoo
  have f := h.inv.fit
  have hN := h.inv.place.stage
  have h27 := f.dim
  have hp27 : 2 ^ D.dim ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) h27
  have hu0 := u0_lt hw hc
  by_cases hm : D.winOf u = w ∧ D.line u / 2 ^ D.k = cc
  · have e1 := (slot_inv hm.1).1
    rw [hm.2] at e1
    have he : u % 16 < 16 := Nat.mod_lt _ (by decide)
    have b1' := h1 (24 * (u % 16) + o) (by omega)
    rw [add_ofNat_add, add_ofNat_add, show 24 * u0 D w cc + (24 * (u % 16) + o) = 24 * u + o by omega] at b1'
    rw [b1']
    have hj := hT (48 * cc + (3 * (u % 16) + o / 8)) (by omega)
    have := byte_of_word hj rfl (show o % 8 < 8 by omega)
    rw [add_ofNat_add, show 8 * (48 * cc + (3 * (u % 16) + o / 8)) + o % 8 = 384 * cc + (24 * (u % 16) + o) by omega] at this
    rw [this, byte_toBytes _ hoo]
    unfold FillData.new tw
    rw [hm.1, hm.2, show (48 * cc + (3 * (u % 16) + o / 8)) / 3 = cc * 16 + u % 16 by omega, show (48 * cc + (3 * (u % 16) + o / 8)) % 3 = o / 8 by omega]
  · have s2' : D.winOf u < w ∨ (D.winOf u = w ∧ D.line u / 2 ^ D.k < cc) := s2.imp_right fun ⟨h3, h4⟩ ↦ ⟨h3, by have := fun e ↦ hm ⟨h3, e⟩; omega⟩
    refine (h2 _ (stageB f h.inv.place hu hoo s1 (by omega) ho) fun hr ↦ ?_).trans (hK u hu s1 s2' ho o hoo)
    have n1 : NoWrap A.stage (24 * 2 ^ D.dim) := by unfold NoWrap; omega
    have t1 := toNat_off n1 (show 24 * u0 D w cc < 24 * 2 ^ D.dim by omega)
    have n3 : NoWrap (A.stage + BitVec.ofNat 64 (24 * u0 D w cc)) 384 := by unfold NoWrap; omega
    have := (inRange_iff n3).1 hr
    rw [t1, toNat_off n1 (by omega)] at this
    obtain ⟨z1, z2, -⟩ := slot (D := D) (w := w) hc (show u - u0 D w cc < 16 by omega)
    rw [show u0 D w cc + (u - u0 D w cc) = u by omega] at z1 z2
    exact hm ⟨z1, z2⟩

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} {st : MachineState} {env : Env}

/-- **The two calls of `free`** after a window's steps. -/
theorem toF3 (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hS : 1136 + rt.budget ≤ S)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st)
    (cont : ∀ st g d, Sg (Fixs A D) (fillW A D c) m S [b1] d → AT A D c m S k b [b1] d (cF3 (pd b)) (fun g d ↦ Win c b1 w g ∧ Kd A D c w d ∧ DW b1 (tw T) d) g st →
      AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End n [b1] st) :
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End (n + 2) [b3, b2, b1] st := by
  have hcl := h.clm.cl (ids := ids) (tb := tb) b
  have hF : (L (pd b)).F + rt.budget ≤ S := by
    have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
    omega
  have s1 : Shape (L (pd b)) [] [] (cF1 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s2 : Shape (L (pd b)) [] [] (cF2 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s3 : Shape (L (pd b)) [] [] (cF3 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hs, hA⟩ := h.back hA s1 (by cases b <;> decide +kernel) (by cases b <;> decide)
  obtain ⟨hB, hM⟩ := hA.p.p
  have hlt := Nat.le_of_lt h.lt
  have N1 := (h.sg.blk b1 (by simp)).1
  have z1 := h.z1
  have keep : ∀ {bs : List (BitVec 64 × Nat)} {d0 d' : DataMem}, b1 ∈ bs → Same (fillW A D c) bs d0 d' → Kd A D c w d0 ∧ DW b1 (tw T) d0 → Kd A D c w d' ∧ DW b1 (tw T) d' := fun hb hk hM ↦
    ⟨hM.1.of h.clm hlt fun q hq ↦ hk q (.inl hq), wa_keep hM.2 N1 (by omega) fun q hq ↦ hk q (.inr ⟨b1, hb, hq⟩)⟩
  have C := hcl.ctx (rt := rt) hs hp
  refine Cl.runs (C.run s1 hA (by simp) noOwn (kF1 b) ⟨?_, trivial⟩ ⟨⟨by rfl, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩)
  · refine (ev_eq _ _).trans (decide_eq_false fun e ↦ ?_)
    have e : BitVec.ofNat 64 (cnt' D w) = BitVec.ofNat 64 0 := hB.g54.symm.trans e
    have := h.cnt
    exact absurd (ofNat_inj (by omega) (by omega) e) (by omega)
  simp only [callE, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
  obtain ⟨⟨hco, hrsp⟩, hrdi⟩ := hck
  refine .done _ (.inr (hcl.free (B := cF2 (pd b)) hs hF hA s1 s2 hm hpc hco hrsp (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl (b := b3) (by simp)
    ((hm.regs .rdi _ hrdi).trans hB.g52) fun st2 g2 hs2 h2 e2 ↦ ?_))
  rw [List.erase_cons_head] at hs2 h2 ⊢
  have h2 := weaken h2 (P' := fun g d ↦ Bk D c b1 b2 b3 w g ∧ Kd A D c w d ∧ DW b1 (tw T) d) fun q ↦ ⟨hB.of fun i _ ↦ e2 i, keep (by simp) q ⟨hM.kd, hM.dw⟩⟩
  have C2 := hcl.ctx (rt := rt) hs2 hp
  obtain ⟨hB2, hM2⟩ := h2.p.p
  refine Cl.runs (C2.run s2 h2 (by simp) noOwn (kF2 b) ⟨?_, trivial⟩ ⟨⟨by rfl, fun _ SS st3 hm hck hpc ↦ ?_⟩, trivial⟩)
  · refine (ev_eq _ _).trans (decide_eq_false fun e ↦ ?_)
    have e : BitVec.ofNat 64 (cnt' D w) = BitVec.ofNat 64 0 := hB2.g54.symm.trans e
    have := h.cnt
    exact absurd (ofNat_inj (by omega) (by omega) e) (by omega)
  simp only [callE, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
  obtain ⟨⟨hco, hrsp⟩, hrdi⟩ := hck
  refine .done _ (.inr (hcl.free (B := cF3 (pd b)) hs2 hF h2 s2 s3 hm hpc hco hrsp (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl (b := b2) (by simp)
    ((hm.regs .rdi _ hrdi).trans hB2.g51) fun st4 g4 hs4 h4 e4 ↦ ?_))
  rw [List.erase_cons_head] at hs4 h4 ⊢
  exact cont st4 g4 _ hs4 (weaken h4 fun q ↦ ⟨(hB2.of fun i _ ↦ e4 i).toWin, keep (by simp) q hM2⟩)

theorem mul2 {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) : (mulS s s').eval env = BitVec.ofNat 64 (x * y) := by
  show BinOp.apply .mul .W64 _ _ = _
  rw [mul64, h, h', ← BitVec.ofNat_mul]

/-- **Where a strip goes.** -/
theorem dst_eval (hc : cc < 64) (f : D.Fit) (hw : w < D.wins) (e43 : env.vars 43 = A.stage) (e47 : env.vars 47 = BitVec.ofNat 64 (2 ^ D.k)) (e48 : env.vars 48 = BitVec.ofNat 64 (2 ^ D.k * 1024))
    (e104 : env.vars 104 = BitVec.ofNat 64 (w / 2 ^ D.k)) (e105 : env.vars 105 = BitVec.ofNat 64 (w % 2 ^ D.k)) (e107 : env.vars 107 = BitVec.ofNat 64 cc) :
    dstS.eval env = A.stage + BitVec.ofNat 64 (24 * u0 D w cc) := by
  have hu := u0_lt hw hc
  have hp27 : 2 ^ D.dim ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) f.dim
  have x3e : ∀ {s : Sym} {x : Nat}, s.eval env = BitVec.ofNat 64 x → (x3 s).eval env = BitVec.ofNat 64 (x + x * 2) := fun h ↦ add_eval h (mulS_eval h)
  have hX : 2 ^ D.k * 1024 * (w / 2 ^ D.k) = w / 2 ^ D.k * (2 ^ D.k * 1024) := Nat.mul_comm _ _
  have a1 := x3e (mul2 (s := v 48) (s' := v 104) e48 e104)
  have a2 := x3e (mul2 (s' := .lit 16) (add_eval (s := v 105) e105 (mul2 (s := v 47) (s' := v 107) e47 e107)) rfl)
  have a3 := mul2 (s' := .lit 8) a2 rfl
  unfold u0 at hu ⊢
  rw [hX] at a1
  have a4 := shl_eval a1 (n := 3) (by decide) (by omega)
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 43) _) _ = _
  rw [add64, add64, e43, a4]
  refine (congrArg (_ + ·) a3).trans ?_
  rw [add_ofNat_add]; congr 2; omega

/-- **The 64 copies.** -/
theorem copies (hp : Placed code k) (h : Clm A D c m S) (hb : padR m = b) (hS : 1136 + rt.budget ≤ S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (hz1 : b1.2 = 24576) (hwg : c.start ≤ w) (hwc : w < c.stop)
    (ho : D.occ.getD w false = true) : ∀ r cc g st, cc + r + 1 = 64 → AT A D c m S k b [b1] d (cG0 (pd b)) (fun g d ↦ GG D c b1 w cc g ∧ KS A D c w cc d ∧ DW b1 (tw (D.win w)) d) g st →
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (HAt A D c m S k b b1 (w + 1) d) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have hok := hcl.ok hs
  have f := h.inv.fit
  have hwW : w < D.wins := by have := h.le; omega
  have hN := h.inv.place.stage
  have hp27 : 2 ^ D.dim ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) f.dim
  have hF : (L (pd b)).F + rt.budget ≤ S := by
    have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
    omega
  obtain ⟨N1, blk⟩ := hs.blk b1 (by simp)
  have s0 : Shape (L (pd b)) [] [] (cG0 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s1 : Shape (L (pd b)) [] [] (cG1 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have sH : Shape (L (pd b)) [] [] (cH (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  intro r
  induction r with
  | zero | succ r ih =>
    intro cc g st hr hA
    have hc : cc < 64 := by omega
    obtain ⟨hG, hK, hT⟩ := hA.p.p
    have hu := u0_lt hwW hc
    have n1 : NoWrap A.stage (24 * 2 ^ D.dim) := by unfold NoWrap; omega
    have t1 := toNat_off n1 (show 24 * u0 D w cc < 24 * 2 ^ D.dim by omega)
    have nd : NoWrap (A.stage + BitVec.ofNat 64 (24 * u0 D w cc)) 384 := by unfold NoWrap; omega
    have ns : NoWrap (b1.1 + BitVec.ofNat 64 (384 * cc)) 384 := by unfold NoWrap at N1 ⊢; rw [toNat_off N1 (by omega)]; omega
    have dW : ∀ i < 384, fillW A D c (A.stage + BitVec.ofNat 64 (24 * u0 D w cc) + BitVec.ofNat 64 i) := fun i hi ↦ by
      obtain ⟨z1, -, -⟩ := slot (D := D) (w := w) hc (show i / 24 < 16 by omega)
      have := stageB f h.inv.place (c := c) (u := u0 D w cc + i / 24) (o := i % 24) (by omega) (by omega) (by omega) (by omega) (by rw [z1]; exact ho)
      rwa [show 24 * (u0 D w cc + i / 24) + i % 24 = 24 * u0 D w cc + i by omega, ← add_ofNat_add] at this
    have sB : ∀ i < 384, InRange b1.1 b1.2 (b1.1 + BitVec.ofNat 64 (384 * cc) + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [add_ofNat_add, inRange_iff N1, toNat_off N1 (by omega)]; omega
    have f16 : (g 17).toNat % 16 = 8 := by
      obtain ⟨p1, p2, p3⟩ := base32 h hb hok rfl hA.fixed
      omega
    refine C.run s0 hA (by simp) noOwn (kG0 b) trivial ⟨⟨by rfl, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩
    simp only [cpE, Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, -⟩ := hck
    have r1 := rsp_base hA s0 hm c5
    have hfb := hok.fb hA.fixed
    have e6 := (hm.regs .rdi _ c6).trans (dst_eval (env := (cG0 (pd b)).envAt k g st.data) hc f hwW (hA.p.con 43 (by decide) (show 43 < 50 by decide)) (hA.p.con 47 (by decide) (show 47 < 50 by decide))
      (hA.p.con 48 (by decide) (show 48 < 50 by decide)) hG.g104 hG.g105 hG.g107)
    refine Eventually.bindR (copyG hok hcl.con hcl.callLift hF f16 hA s0 (by simp) noOwn hm hpc c1 c2 c3 (by simp) c4 r1 e6 ((hm.regs .rsi _ c7).trans hG.g59) (n := 384)
      (by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ c8]; rfl) (by decide) (.inl ⟨rfl, rfl, fun i hi ↦ .inl (dW i hi)⟩) (fun i hi ↦ .inr (.inl (.inr ⟨b1, by simp, sB i hi⟩))) nd ns
      (ChunkWalk.apart_of (by omega) (by omega) fun i hi j hj e ↦ (blk _ (e ▸ sB j hj)).2.2.1 (dW i hi)) (fun _ _ hq ↦ by cases hq) (fun _ _ hq ↦ by cases hq)
      (M := fun g d ↦ GG D c b1 w cc g ∧ KS A D c w (cc + 1) d ∧ DW b1 (tw (D.win w)) d) fun d' k1 k2 k3 ↦ ?_) fun st2 h2 ↦ ?_
    · have same := hs.keep0 hcl k1
      have kO : ∀ q, fillW A D c q ∨ InWords [b1] q → ¬ InRange (A.stage + BitVec.ofNat 64 (24 * u0 D w cc)) 384 q → d'.get? q = st1.data.dmem.get? q := fun q hq hr ↦
        k3 q hr fun hl ↦ (hok.off q ((hok.scrR q).2 (by have : S = _ := rfl; omega))).2 hq
      have hT1 : DW b1 (tw (D.win w)) st1.data.dmem := wa_keep hT N1 (by omega) fun q hq ↦ same q (.inr ⟨b1, by simp, hq⟩)
      have hK1 : KS A D c w cc st1.data.dmem := fun u hu s1 s2 ho' o hoo ↦ (same _ (.inl (stageB f h.inv.place hu hoo s1 (by omega) ho'))).trans (hK u hu s1 s2 ho' o hoo)
      refine ⟨⟨hG.toWin.of fun _ _ ↦ rfl, hG.g59, hG.g104, hG.g105, hG.g106, hG.g107⟩, hK1.next h hwW hc hT1 hwc k2 fun q hq hr ↦ kO q (.inl hq) hr, wa_keep hT1 N1 (by omega) fun q hq ↦ kO q (.inr ⟨b1, by simp, hq⟩) fun hr ↦ ?_⟩
      have := (inRange_iff nd).1 hr
      obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
      exact (blk _ hq).2.2.1 (dW i hi)
    · have h2 : AT A D c m S k b [b1] d (cG1 (pd b)) (fun g d ↦ GG D c b1 w cc g ∧ KS A D c w (cc + 1) d ∧ DW b1 (tw (D.win w)) d) _ st2 := h2
      generalize gOf [] ((cG0 (pd b)).envAt k g st.data) = g2 at h2
      obtain ⟨hG, hK, hT⟩ := h2.p.p
      have el : leftG.eval ((cG1 (pd b)).envAt k g2 st2.data) = BitVec.ofNat 64 (1024 - 16 * (cc + 1)) :=
        (subN_eval (env := (cG1 (pd b)).envAt k g2 st2.data) (a := v 106) (a' := .lit 16) hG.g106 rfl (by omega)).trans (by congr 1)
      have cm : moreG.eval ((cG1 (pd b)).envAt k g2 st2.data) = decide (cc + 1 < 64) := (le_eval (env := (cG1 (pd b)).envAt k g2 st2.data) (s := .lit 16) rfl el (by decide) (by omega)).trans (decide_eq_decide.mpr (by omega))
      have keep : ∀ {d' : DataMem}, (∀ q, ¬ scratch m S q → ¬ InLim ((cG1 (pd b)).envAt k g2 st2.data) [] q → d'.get? q = st2.data.dmem.get? q) → KS A D c w (cc + 1) d' ∧ DW b1 (tw (D.win w)) d' := fun hk ↦
        have same := hs.keep0 hcl hk
        ⟨fun u hu s1 s2 ho' o hoo ↦ (same _ (.inl (stageB f h.inv.place hu hoo s1 (by omega) ho'))).trans (hK u hu s1 s2 ho' o hoo), wa_keep hT N1 (by omega) fun q hq ↦ same q (.inr ⟨b1, by simp, hq⟩)⟩
      refine C.run s1 h2 (by simp) noOwn (kG1 b) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st3 hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st3 hm hck hpc ↦ ?_⟩, trivial⟩
      · have hc1 : cc + 1 < 64 := of_decide_eq_true (cm.symm.trans c1)
        first
        | (exfalso; omega)
        | (refine Exists.elim (C.to (own := []) (P' := fun g d ↦ GG D c b1 w (cc + 1) g ∧ KS A D c w (cc + 1) d ∧ DW b1 (tw (D.win w)) d) h2 s1 noOwn s0 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
             (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨?_, keep hk⟩) fun g3 h3 ↦ ih (cc + 1) g3 st3 (by omega) h3
           refine ⟨hG.toWin.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, ?_, hG.g104, hG.g105, el, add_eval (env := (cG1 (pd b)).envAt k g2 st2.data) (s := v 107) (s' := .lit 1) hG.g107 rfl⟩
           show BinOp.apply .add .W64 (BitVec.ofNat 64 384) (g2 59) = _
           rw [add64, BitVec.add_comm, hG.g59, add_ofNat_add]; congr 2)
      · have hc1 : ¬ cc + 1 < 64 := of_decide_eq_false (cm.symm.trans c1)
        refine .done _ (C.to (own := []) (P' := fun g d ↦ Win c b1 (w + 1) g ∧ Kd A D c (w + 1) d) h2 s1 noOwn sH hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
          (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hG.toArg.of fun i hi ↦ ChunkWalk.gOf_low (N := 53) (by rfl) _ (by omega), hG.g50, ?_⟩, ks_all (by have := (keep hk).1; rwa [show cc + 1 = 64 by omega] at this)⟩)
        show BinOp.apply .add .W64 (BitVec.ofNat 64 1) (g2 53) = _
        rw [add64, hG.g53, ← BitVec.ofNat_add, Nat.add_comm]

/-- **A window's strips**: two divisions, and the copies. -/
theorem strips (hp : Placed code k) (h : Clm A D c m S) (hb : padR m = b) (hS : 1136 + rt.budget ≤ S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (hz1 : b1.2 = 24576) (hwg : c.start ≤ w) (hwc : w < c.stop)
    (ho : D.occ.getD w false = true) (hA : AT A D c m S k b [b1] d (cF3 (pd b)) (fun g d ↦ Win c b1 w g ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) g st) :
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (HAt A D c m S k b b1 (w + 1) d) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have f := h.inv.fit
  have hwW : w < D.wins := by have := h.le; omega
  obtain ⟨z1, -, -, -, z5, z6⟩ := sizes f
  have N1 := (hs.blk b1 (by simp)).1
  have sF : Shape (L (pd b)) [] [] (cF3 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s1 : ∀ z, Shape (L (pd b)) [] [] (cV1 z (pd b)) := fun z ↦ by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have s2 : ∀ z, Shape (L (pd b)) [] [] (cV2 z (pd b)) := fun z ↦ by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have s3 : Shape (L (pd b)) [] [] (cV3 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s4 : Shape (L (pd b)) [] [] (cV4 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s5 : Shape (L (pd b)) [] [] (cG0 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have vlo : ∀ v : Nat, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have keep : ∀ {d0 d' : DataMem}, (∀ q, ¬ scratch m S q → d'.get? q = d0.get? q) → Kd A D c w d0 ∧ DW b1 (tw (D.win w)) d0 → Kd A D c w d' ∧ DW b1 (tw (D.win w)) d' := fun hk hM ↦
    have same := hs.keep0 (env := (cF3 (pd b)).envAt k g st.data) hcl fun q h1 _ ↦ hk q h1
    ⟨hM.1.of h (Nat.le_of_lt hwc) fun q hq ↦ same q (.inl hq), wa_keep hM.2 N1 (by omega) fun q hq ↦ same q (.inr ⟨b1, by simp, hq⟩)⟩
  have keep' : ∀ {env : Env} {d0 d' : DataMem}, (∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) → Kd A D c w d0 ∧ DW b1 (tw (D.win w)) d0 → Kd A D c w d' ∧ DW b1 (tw (D.win w)) d' := fun hk ↦
    keep fun q h1 ↦ hk q h1 (by rintro ⟨_, h, _⟩; cases h)
  have set : ∀ {g : Nat → BitVec 64} {j : Nat} {v : BitVec 64}, 60 ≤ j → ∀ i < 60, setG g j v i = g i := fun hj i hi ↦ setG_ne (by omega)
  obtain ⟨hW, hM⟩ := hA.p.p
  have g47 : g 47 = BitVec.ofNat 64 (2 ^ D.k) := hA.p.con 47 (by decide) (show 47 < 50 by decide)
  -- the first division, in either width
  have rest : ∀ z g st, AT A D c m S k b [b1] d (cV1 z (pd b)) (fun g d ↦ Win c b1 w g ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) g st →
      Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (HAt A D c m S k b b1 (w + 1) d) st := fun z g st hA ↦ by
    obtain ⟨hW, hM⟩ := hA.p.p
    have hd := divRows b z
    refine Eventually.bindR (divV (b32 := z) (r := .rcx) (sN := v 53) (sD := v 47) (N := w) (D := 2 ^ D.k) (P' := fun g d ↦ (Win c b1 w g ∧ g 60 = BitVec.ofNat 64 (w / 2 ^ D.k) ∧ g 61 = BitVec.ofNat 64 (w % 2 ^ D.k)) ∧
      Kd A D c w d ∧ DW b1 (tw (D.win w)) d) hp C.hl C.ok C.con (s1 z) (s2 z) (by cases b <;> decide) (Nat.le_refl _) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, by cases z <;> rfl, by cases z <;> rfl, by cases z <;> rfl⟩ z6 (by omega) (fun _ ↦ by omega)
      (fun g d j v hj _ q ↦ ⟨q.1.of fun i hi ↦ set hj i (by omega), q.2⟩) (fun g' hg ↦ ⟨?_, (hg 47 (by decide)).trans (hA.p.con 47 (by decide) (show 47 < 50 by decide))⟩)
      (fun g d d' q e1 e2 hk ↦ ⟨⟨q.1, e1, e2⟩, keep hk q.2⟩) hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    · show (low _ (g' 53)).toNat = w
      rw [hg 53 (by decide), hW.g53]
      cases z
      · rw [ite_eq_right (by decide), low_W64]; exact toNat_ofNat_of (by omega)
      · exact vlo _ (by omega)
    obtain ⟨⟨hW1, e60, e61⟩, hM1⟩ := h1.p.p
    refine C.run (s2 z) h1 (by simp) noOwn (kV2 b z) trivial ⟨⟨trivial, fun _ SS st2 hm hck hpc ↦ ?_⟩, trivial⟩
    obtain ⟨g2, h2⟩ := C.to (own := []) (P' := fun g d ↦ (Win c b1 w g ∧ g 104 = BitVec.ofNat 64 (w / 2 ^ D.k) ∧ g 105 = BitVec.ofNat 64 (w % 2 ^ D.k)) ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) h1 (s2 z) noOwn s3 hm hpc
      ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hW1.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, e60, e61⟩, keep' hk hM1⟩
    have hd := divStrip b
    refine Eventually.bindR (divV (b32 := true) (r := .r13) (sN := .lit 1024) (sD := .lit 16) (N := 1024) (D := 16) (P' := fun g d ↦ ((Win c b1 w g ∧ g 104 = BitVec.ofNat 64 (w / 2 ^ D.k) ∧ g 105 = BitVec.ofNat 64 (w % 2 ^ D.k)) ∧
      g 61 = BitVec.ofNat 64 0) ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) hp C.hl C.ok C.con s3 s4 (by cases b <;> decide) (Nat.le_refl _) rfl rfl rfl
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, by rfl, by rfl, by rfl⟩ (by decide) (by decide) (fun _ ↦ by decide)
      (fun g d j v hj hj' q ↦ ⟨⟨q.1.1.of fun i hi ↦ set hj i (by omega), (setG_ne (by omega)).trans q.1.2.1, (setG_ne (by omega)).trans q.1.2.2⟩, q.2⟩) (fun g' hg ↦ ⟨vlo _ (by decide), rfl⟩) (fun g d d' q e1 e2 hk ↦ ⟨⟨q.1, e2⟩, keep hk q.2⟩)
      (P := fun g d ↦ (Win c b1 w g ∧ g 104 = BitVec.ofNat 64 (w / 2 ^ D.k) ∧ g 105 = BitVec.ofNat 64 (w % 2 ^ D.k)) ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) h2) fun st3 ⟨g3, h3⟩ ↦ ?_
    obtain ⟨⟨⟨hW3, e104, e105⟩, e61⟩, hM3⟩ := h3.p.p
    have e106 : (subS (.lit 1024) (v 61)).eval ((cV4 (pd b)).envAt k g3 st3.data) = BitVec.ofNat 64 (1024 - 0) := subN_eval (env := (cV4 (pd b)).envAt k g3 st3.data) (a := .lit 1024) (a' := v 61) rfl e61 (by decide)
    refine C.run s4 h3 (by simp) noOwn (kV4 b) ⟨?_, trivial⟩ ⟨⟨trivial, fun _ SS st4 hm hck hpc ↦ ?_⟩, trivial⟩
    · exact (gt_eval (s := .lit 16) rfl e106 (by decide) (by decide)).trans (decide_eq_false (by decide))
    obtain ⟨g4, h4⟩ := C.to (own := []) (P' := fun g d ↦ GG D c b1 w 0 g ∧ KS A D c w 0 d ∧ DW b1 (tw (D.win w)) d) h3 s4 noOwn s5 hm hpc
      ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦
        have hk := keep' hk hM3
        ⟨⟨hW3.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, hW3.g50.trans (BitVec.add_zero _).symm, e104, e105, e106, rfl⟩, ks_zero hk.1, hk.2⟩
    exact copies hp h hb hS hs hz1 hwg hwc ho 63 0 g4 st4 rfl h4
  refine C.run sF hA (by simp) noOwn (kF3 b) trivial ⟨⟨trivial, fun ⟨c1, _⟩ ↦ ?_⟩, ⟨trivial, fun _ SS st1 hm hck hpc ↦ ?_⟩, ⟨trivial, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩
  · exfalso
    have e : g 47 = 0 := of_decide_eq_true ((zero_eval (env := (cF3 (pd b)).envAt k g st.data) (s := v 47)).symm.trans c1)
    have e : BitVec.ofNat 64 (2 ^ D.k) = BitVec.ofNat 64 0 := g47.symm.trans e
    exact absurd (ofNat_inj (by omega) (by omega) e) (by omega)
  · refine Exists.elim (C.to (own := []) (P' := fun g d ↦ Win c b1 w g ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) hA sF noOwn (s1 true) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hW.of fun _ _ ↦ rfl, keep' hk hM⟩) fun g1 h1 ↦ rest true g1 st1 h1
  · refine Exists.elim (C.to (own := []) (P' := fun g d ↦ Win c b1 w g ∧ Kd A D c w d ∧ DW b1 (tw (D.win w)) d) hA sF noOwn (s1 false) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hW.of fun _ _ ↦ rfl, keep' hk hM⟩) fun g1 h1 ↦ rest false g1 st1 h1

#guard_axioms toF3
#guard_axioms strips

end

end

end ProverX64V3Clmul.Whir.FillStrips
