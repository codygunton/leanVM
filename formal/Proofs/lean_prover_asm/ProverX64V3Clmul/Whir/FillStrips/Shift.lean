module

public import ProverX64V3Clmul.Whir.FillStrips.Scatter

/-!
# The sparse transform's first pass: the blocks of a sparse step's nonzeros

- `blW`: the block of `2^(s+1)` positions that holds a nonzero. `Sh`, `ShM`: in the loops that compute them, `q` of them done.
- `shift`: **from the start of sparse step `s` to the blocks of all nonzeros** in `blocks`, by four loops: sixteen, four or one at a turn, and four without vectors.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 xor64 shl64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw shrS_eval)

@[expose] public section

/-- **The block of step `s`** that the nonzero `i` of window `w` is in. -/
abbrev blW (D : FillData) (w s i : Nat) : BitVec 64 := BitVec.ofNat 64 (lp' D w i / 2 ^ (s + 1))

/-- **The ghosts of the loops**, `q` nonzeros done. -/
structure Sh (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w q : Nat) (g : Nat → BitVec 64) : Prop extends Bk D c b1 b2 b3 w g where
  g57 : g 57 = b2.1 + BitVec.ofNat 64 (8 * q)
  g58 : g 58 = b3.1 + BitVec.ofNat 64 (8 * q)

/-- **What memory holds there.** -/
structure ShM (A : FillAt) (D : FillData) (c : Claim) (b1 b3 : BitVec 64 × Nat) (w s : Nat) (T : Array E) (q : Nat) (d : DataMem) : Prop extends Mm A D c b1 w T d where
  bl : WA b3.1 (blW D w s) q d

/-- **The blocks of all nonzeros are computed.** -/
structure Dn (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Bk D c b1 b2 b3 w g where
  g60 : g 60 = BitVec.ofNat 64 (cnt' D w - 1)

abbrev AtK [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 b2 b3 : BitVec 64 × Nat) (d : DataMem) (w s : Nat) (T : Array E) (st : MachineState) : Prop :=
  ∃ g, AT2 A D c m S k b b1 b2 b3 d (cK 54 s (pd b)) (fun g d ↦ Dn D c b1 b2 b3 w g ∧ ShM A D c b1 b3 w s T (cnt' D w) d) g st

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s q : Nat} {g : Nat → BitVec 64} {T : Array E}

/-! ## Numbers -/

theorem and_hi (n : Nat) {j : Nat} (hj : j = 2 ∨ j = 4) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ j) = BitVec.ofNat 64 (n / 2 ^ j * 2 ^ j) := by
  have e : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ j) = (BitVec.ofNat 64 n >>> j) <<< j := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : (BitVec.ofNat 64 (2 ^ 64 - 2 ^ j)).getLsbD i = decide (j ≤ i) := by
      rcases hj with rfl | rfl
      · exact (by decide : ∀ i < 64, (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2)).getLsbD i = decide (2 ≤ i)) i hi
      · exact (by decide : ∀ i < 64, (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4)).getLsbD i = decide (4 ≤ i)) i hi
    rw [BitVec.getLsbD_and, this, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : j ≤ i
    · simp [h, hi, show ¬ i < j by omega, show j + (i - j) = i by omega]
    · simp [h, show i < j by omega]
  have h1 : n / 2 ^ j * 2 ^ j ≤ n := Nat.div_mul_le_self _ _
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_ofNat_of hn, toNat_ofNat_of (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

theorem and_3 (n : Nat) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 3 = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 3 % 2 ^ 64 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st st' : MachineState} {env : Env} {n : Nat}

theorem low12_eval (h : env.vars 54 = BitVec.ofNat 64 n) (h4 : n % 16 < 4) : low12.eval env = true := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 54) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = true
  rw [h]
  have h8 : ∀ y : BitVec 8, y.toNat % 16 < 4 → y &&& 12#8 = 0#8 := by decide
  have hy : ((BitVec.ofNat 64 n).setWidth 8).toNat % 16 < 4 := by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e : BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 12) = ((BitVec.ofNat 64 n).setWidth 8 &&& 12#8).setWidth 64 := rfl
  rw [e, h8 _ hy]; rfl

/-- `a ≤ b`, as two flags give it. -/
theorem le_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (leS s s').eval env = decide (x ≤ y) := by
  show ((ltS s s').eval env || (eqS s s').eval env) = _
  rw [ev_ult, ev_eq, h, h', toNat_ofNat_of hx, toNat_ofNat_of hy]
  by_cases h1 : x = y
  · subst h1; simp
  · have h2 : ¬ BitVec.ofNat 64 x = BitVec.ofNat 64 y := fun e ↦ h1 (ofNat_inj hx hy e)
    by_cases h3 : x < y
    · simp [h3, Nat.le_of_lt h3]
    · simp [h2, h3, show ¬ x ≤ y by omega]

theorem eq_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (eqS s s').eval env = decide (x = y) := by
  rw [ev_eq, h, h']
  exact decide_eq_decide.mpr ⟨fun e ↦ ofNat_inj hx hy e, fun e ↦ by rw [e]⟩

theorem lt_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (ltS s s').eval env = decide (x < y) := by rw [ev_ult, h, h', toNat_ofNat_of hx, toNat_ofNat_of hy]

/-- A smaller number less a larger one. -/
theorem neg_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) (hxy : x < y) (hy : y < 2 ^ 64) :
    (subS s s').eval env = BitVec.ofNat 64 (2 ^ 64 - (y - x)) := by
  show BinOp.apply .sub .W64 _ _ = _
  rw [sub64, h, h']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_of hy, toNat_ofNat_of (a := x) (by omega), toNat_ofNat_of (by omega)]; omega

omit [Host] in
/-- A limit's bytes. -/
theorem inLim1 [Kraken.Labels] {env : Env} {r o e n : Nat} {a q : BitVec 64} (hr : env.regions[r]? = some (a, n)) (h : InLim env [(r, o, e)] q) : a.toNat + o ≤ q.toNat ∧ q.toNat < a.toNat + e := by
  obtain ⟨p, hp, a', n', hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hp; subst hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  exact ⟨h1, h2⟩

omit [Host] in
theorem limOk {X : Cut2} {r o e n : Nat} {a : BitVec 64} (hr : (X.regions g)[r]? = some (a, n)) (he : e ≤ n) :
    ∀ p ∈ [(r, o, e)], ∀ b n', (X.regions g)[p.1]? = some (b, n') → p.2.2 ≤ n' := fun p hp b' n' hb ↦ by
  rw [List.mem_singleton] at hp; subst hp
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb)); exact he

theorem Dn.to54 (hA : AT2 A D c m S k b b1 b2 b3 d (cK 62 s (pd b)) (fun g d ↦ (Dn D c b1 b2 b3 w g ∧ g 62 = g 54) ∧ ShM A D c b1 b3 w s T (cnt' D w) d) g st) :
    AtK A D c m S k b b1 b2 b3 d w s T st := by
  have e : g 62 = g 54 := hA.p.p.1.2
  have hA := weaken (P' := fun g d ↦ Dn D c b1 b2 b3 w g ∧ ShM A D c b1 b3 w s T (cnt' D w) d) hA fun q ↦ ⟨q.1.1, q.2⟩
  have lk : ∀ p ∈ (cK 62 s (pd b)).labels, (cK 62 s (pd b)).labels.lookup p.1 = some p.2 :=
    (by decide : ∀ p ∈ (L 0).labs, (L 0).labs.lookup p.1 = some p.2)
  have hw : (cK 62 s (pd b)).words.all (fun w ↦ flat w.v) = true := by
    show (stW s (pd b) ++ (L (pd b)).words).all _ = true
    cases b <;> rfl
  have hr := hA.m.regs
  refine ⟨_, reRet (r := 1958) (regs := (cK 54 s (pd b)).regs) hA hw lk rfl rfl rfl rfl fun q hq ↦ ?_⟩
  have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .ptr 0 (1104 + pd b)), (.rsi, .var 54), (.rbx, .var 60), (.rdi, .var 52), (.r13, .lit 1024), (.r12, .lit s)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr .rsp _ rfl
  · exact hr .rbp _ rfl
  · exact (hr .rsi _ rfl).trans e
  · exact hr .rbx _ rfl
  · exact hr .rdi _ rfl
  · exact hr .r13 _ rfl
  · exact hr .r12 _ rfl

/-! ## A turn of the loops -/

theorem Sh.regs (h : Hd A D c m S b1 b2 b3 w d) (hP : Sh D c b1 b2 b3 w q g) {N : Nat} (hN : q + N ≤ cnt' D w) (h0 : 0 < N) :
    (∀ p ∈ [(57, 8 * N)], Reg (Fix2 A D b2) (g p.1) p.2) ∧ OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) [(58, 8 * N)] g := by
  have z2 := h.z2
  have z3 := h.z3
  refine ⟨rx1 ?_, own1 ?_⟩
  · rw [hP.g57]; exact regSub (h.sg.blk b2 (by simp)).1 (by omega) (by omega) fun _ hq ↦ .inr hq
  · rw [hP.g58]; exact blkReg (by simp) (h.sg.blk b3 (by simp)).1 (by omega) (by omega)

/-- **The words of a turn**: `N` more blocks. -/
theorem Sh.turn (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) {X : Cut2} {N : Nat} {P : (Nat → BitVec 64) → DataMem → Prop} (sX : Shape (L (pd b)) [(57, 8 * N)] [(58, 8 * N)] X)
    (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (hP : Sh D c b1 b2 b3 w q g) (hN : q + N ≤ cnt' D w) (hM : ShM A D c b1 b3 w s T q st.data.dmem) {SS : SState}
    (hm : Match (X.envAt k g st.data) SS st'.data) (hst : stores 23 0 N (shS s) SS = true)
    (hs' : ∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) [(23, 0, 8 * N)] q → st'.data.dmem.get? q = st.data.dmem.get? q) : ShM A D c b1 b3 w s T (q + N) st'.data.dmem := by
  have z2 := h.z2
  have z3 := h.z3
  have N2 := (h.sg.blk b2 (by simp)).1
  have N3 := (h.sg.blk b3 (by simp)).1
  have hn := h.cnt.2.2.1
  have r22 : (X.envAt k g st.data).regions[22]? = some (g 57, 8 * N) := by
    show (X.regions g)[22]? = _
    rw [Cut.regions_get, sX.rs]; rfl
  have r23 : (X.envAt k g st.data).regions[23]? = some (g 58, 8 * N) := sX.own_get (i := 0) rfl g
  have lt : ∀ i < cnt' D w, lp' D w i < 1024 := fun i hi ↦ (own_at h.clm.inv.fit (by unfold cnt' at hi; omega)).2.2
  have hl : ∀ p, InLim (X.envAt k g st.data) [(23, 0, 8 * N)] p → b3.1.toNat + 8 * q ≤ p.toNat ∧ p.toNat < b3.1.toNat + 8 * (q + N) := fun p hp ↦ by
    have := inLim1 r23 hp
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · omega
    · rw [hP.g58, toNat_off N3 (by omega)] at this; omega
  have hX : ∀ p, InLim (X.envAt k g st.data) [(23, 0, 8 * N)] p → InRange b3.1 b3.2 p := fun p hp ↦ by have := hl p hp; exact (inRange_iff N3).2 (by omega)
  refine ⟨hM.toMm.keep h hX hs', fun j hj ↦ ?_⟩
  by_cases e : j < q
  · refine word_keep ((h.cl2 (ids := True) (tb := 0) b).ok h.sg2) hs' (fun o ho ↦ .inr (.inr ⟨b3, by simp, (in_blk N3 (by omega) ho).1⟩)) (fun o ho hx ↦ ?_) (hM.bl j e)
    have := (in_blk (i := j) N3 (by omega) ho).2
    have := hl _ hx; omega
  · have h1 := word_new hm r23 (o := 0) hst (by omega) (s := j - q) (by omega)
    rw [hP.g58, add_ofNat_add, show 8 * q + 8 * (0 + (j - q)) = 8 * j by omega] at h1
    have h2 : (Sym.load 22 (8 * (j - q)) 8).eval (X.envAt k g st.data) = lpW D w j := by
      refine load_word (b := b2.1 + BitVec.ofNat 64 (8 * j)) ?_ ?_
      · rw [Env.base_eq r22, hP.g57, add_ofNat_add]; congr 2; omega
      · refine (h.loc j (by omega)).of_agree fun o ho ↦ ?_
        exact hA.p.fix _ (.inr (in_blk N2 (by omega) ho).1)
    have h3 : (shS s (j - q)).eval (X.envAt k g st.data) = blW D w s j := shrS_eval (q := .load 22 (8 * (j - q)) 8) h2 (by have := lt j (by omega); omega) (by omega)
    rw [← h3]; exact h1

/-! ## The loops -/

/-- The places of a loop whose next words are at `51 + 8 · 60` and `52 + 8 · 60`. -/
theorem Sh.al {X : Cut2} {m' : MachineData} (sX : Shape (L (pd b)) [(57, 8 * n)] [(58, 8 * n)] X) (hP : Sh D c b1 b2 b3 w q g) {s' : Sym} {y : Nat} {o : Int} {b' : BitVec 64} {j : Nat} (hj : g j = b')
    (hs : s'.eval (X.envAt k g m') = BitVec.ofNat 64 y) (e : b' + BitVec.ofNat 64 (8 * y) = b3.1 + BitVec.ofNat 64 (8 * q) + BitVec.ofInt 64 o) (h60 : g 60 = BitVec.ofNat 64 q) :
    ∀ p ∈ [(addS (v 51) (mulS (v 60) (.lit 8)), 22, (0 : Int)), (addS (v j) (mulS s' (.lit 8)), 23, o)], p.1.eval (X.envAt k g m') = (X.envAt k g m').base p.2.1 + BitVec.ofInt 64 p.2.2 := by
  have r22 : (X.envAt k g m').regions[22]? = some (g 57, 8 * n) := by
    show (X.regions g)[22]? = _
    rw [Cut.regions_get, sX.rs]; rfl
  have r23 : (X.envAt k g m').regions[23]? = some (g 58, 8 * n) := sX.own_get (i := 0) rfl g
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [Env.base_eq r22, hP.g57]
    exact (word_eval (env := X.envAt k g m') (s := v 60) hP.g51 h60).trans (BitVec.add_zero _).symm
  · rw [Env.base_eq r23, hP.g58]
    exact (word_eval (env := X.envAt k g m') hj hs).trans e

section
variable (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10)
include hp h hs

omit hp h hs in
/-- The end of the loops: an edge to the cut after them. -/
theorem goK {tr : MachineState → (MachineState → Prop) → Prop} (C : Ctx (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) (L (pd b)) (Gj A D) code k tr) {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + 1123))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hck : edge (L (pd b)) σ X (cK 62 s (pd b)) SS lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hB : Bk D c b1 b2 b3 w (gOf σ (X.envAt k g st.data))) (e62 : gOf σ (X.envAt k g st.data) 62 = BitVec.ofNat 64 (cnt' D w))
    (e60 : gOf σ (X.envAt k g st.data) 60 = BitVec.ofNat 64 (cnt' D w - 1))
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → ShM A D c b1 b3 w s T (cnt' D w) st'.data.dmem) :
    AtK A D c m S k b b1 b2 b3 d w s T st' :=
  Exists.elim (C.to (own := []) hA sX hoX (B := cK 62 s (pd b)) ⟨rfl, rfl, rfl, rfl⟩ hm hpc hck hlim (by simp) noOwn (fun _ hq ↦ by cases hq)
    (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨⟨hB, e60⟩, e62.trans hB.g54.symm⟩, mem hk⟩) fun _ h' ↦ Dn.to54 h'

/-- **Four at a turn, without vectors**, the last loop. -/
theorem r2loop : ∀ r q g st, q + 4 * (r + 1) = cnt' D w →
    AT2 A D c m S k b b1 b2 b3 d (cR2 s (pd b)) (fun g d ↦ (Sh D c b1 b2 b3 w q g ∧ g 60 = BitVec.ofNat 64 q ∧ g 61 = BitVec.ofNat 64 q - 1) ∧ ShM A D c b1 b3 w s T q d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sR : Shape (L (pd b)) [(57, 8 * 4)] [(58, 8 * 4)] (cR2 s (pd b)) := sCut
  intro r
  induction r with
  | zero | succ r ih =>
    intro q g st hq hA
    obtain ⟨⟨hP, q60, q61⟩, hM⟩ := hA.p.p
    obtain ⟨hx, ho⟩ := hP.regs h (N := 4) (by omega) (by decide)
    have r23 : ((cR2 s (pd b)).regions g)[23]? = some (g 58, 8 * 4) := sR.own_get (i := 0) rfl g
    have hlim := limOk (o := 0) r23 (Nat.le_refl _)
    have e60 : (addS (.lit 4) (v 60)).eval ((cR2 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q + 4) := Eq.trans (add_eval (s := .lit 4) (s' := v 60) rfl q60) (by rw [Nat.add_comm])
    have e61 : (addS (.lit 4) (v 61)).eval ((cR2 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q + 3) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 61) = _
      rw [add64, q61, BitVec.ofNat_add]; bv_omega
    have cm : more2.eval ((cR2 s (pd b)).envAt k g st.data) = !decide (cnt' D w = q + 4) := congrArg (!·) (eq_eval (s := v 54) hP.g54 e60 (by omega) (by omega))
    refine C.run sR hA hx ho (kR2 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;>
      obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck <;> have c1 := cm.symm.trans c1
    · first
      | (exfalso; simp at c1; omega)
      | have q57 : (pl (v 57) 32).eval ((cR2 s (pd b)).envAt k g st.data) = b2.1 + BitVec.ofNat 64 (8 * (q + 4)) := by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 57) = _
          rw [add64, hP.g57, BitVec.add_comm, add_ofNat_add]; rfl
        have q58 : (pl (v 58) 32).eval ((cR2 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (q + 4)) := by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 58) = _
          rw [add64, hP.g58, BitVec.add_comm, add_ofNat_add]; rfl
        have hP' : Sh D c b1 b2 b3 w (q + 4) (gOf [(57, pl (v 57) 32), (58, pl (v 58) 32), (60, addS (.lit 4) (v 60)), (61, addS (.lit 4) (v 61))] ((cR2 s (pd b)).envAt k g st.data)) :=
          ⟨hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, q57, q58⟩
        obtain ⟨hx', ho'⟩ := hP'.regs h (N := 4) (by omega) (by decide)
        have q61' : BitVec.ofNat 64 (q + 3) = BitVec.ofNat 64 (q + 4) - 1 := by rw [show q + 4 = (q + 3) + 1 by omega, BitVec.ofNat_add (q + 3) 1]; bv_omega
        exact Exists.elim (C.to hA sR ho sR hm hpc h3 hlim hx' ho' (hP'.al sR (j := 52) (y := q + 3) hP'.g52 e61 (by
            rw [show 8 * (q + 4) = 8 * (q + 3) + 8 by omega, BitVec.ofNat_add, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 from rfl]; bv_omega) e60) (fun _ hq ↦ by cases hq) fun hk ↦
          ⟨⟨hP', e60, e61.trans q61'⟩, hP.turn h hs sR hA (by omega) hM hm h4 hk⟩) fun g' h' ↦ ih (q + 4) g' st' (by omega) h'
    · have c1 : cnt' D w = q + 4 := by simpa using c1
      have q62 : (lp (addS (.lit 4) (v 61)) 1).eval ((cR2 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q + 3 + 1) := add_eval (s := addS (.lit 4) (v 61)) e61 rfl
      exact .done _ (goK C hA sR ho hm hpc h3 hlim (hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi) (q62.trans (by rw [c1]))
        (e61.trans (by rw [c1]; rfl)) fun hk ↦ by rw [c1]; exact hP.turn h hs sR hA (by omega) hM hm h4 hk)

/-- An edge to that loop, `q` nonzeros done. -/
theorem goR2 {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + 1109))
    {lim : List (Nat × Nat × Nat)} {qS : Sym} (hck : edge (L (pd b)) (σ2 qS) X (cR2 s (pd b)) SS lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hB : Bk D c b1 b2 b3 w g) (hqS : qS.eval (X.envAt k g st.data) = BitVec.ofNat 64 q) (hq : q < cnt' D w) (h4 : (cnt' D w - q) % 4 = 0)
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → ShM A D c b1 b3 w s T q st'.data.dmem) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st' := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sR : Shape (L (pd b)) [(57, 8 * 4)] [(58, 8 * 4)] (cR2 s (pd b)) := sCut
  have hP' : Sh D c b1 b2 b3 w q (gOf (σ2 qS) (X.envAt k g st.data)) := ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, word_eval (j := 51) hB.g51 hqS, word_eval (j := 52) hB.g52 hqS⟩
  have e61 : (subS qS (.lit 1)).eval (X.envAt k g st.data) = BitVec.ofNat 64 q - 1 := by
    show BinOp.apply .sub .W64 _ (BitVec.ofNat 64 1) = _
    rw [sub64, hqS]; rfl
  obtain ⟨hx', ho'⟩ := hP'.regs h (N := 4) (by omega) (by decide)
  refine Exists.elim (C.to hA sX hoX sR hm hpc hck hlim hx' ho' (fun p hp ↦ ?_) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hP', hqS, e61⟩, mem hk⟩) fun g' h' ↦
    r2loop hp h hs ((cnt' D w - q) / 4 - 1) q g' st' (by omega) h'
  have hp : p ∈ [(addS (v 51) (mulS (v 60) (.lit 8)), 22, (0 : Int)), (addS (v 52) (mulS (v 61) (.lit 8)), 23, -8)] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine Eq.trans (word_eval (b' := b2.1) (x := q) (s := v 60) (by exact hP'.g51) (by exact hqS)) ?_
    exact hP'.g57.symm.trans (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 (gOf (σ2 qS) (X.envAt k g st.data) 52) (BinOp.apply .mul .W64 ((subS qS (.lit 1)).eval (X.envAt k g st.data)) (BitVec.ofNat 64 8)) =
      gOf (σ2 qS) (X.envAt k g st.data) 58 + BitVec.ofInt 64 (-8)
    rw [hP'.g58, hP'.g52, add64, mul64, e61, show 8 * q = q * 8 from Nat.mul_comm _ _, BitVec.ofNat_mul, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 from rfl]; bv_omega

/-- **One at a turn**, `q0` words done before and `j` in the loop. -/
theorem r1loop {q0 : Nat} (h0 : q0 % 4 = 0) (hq0 : q0 + cnt' D w % 4 ≤ cnt' D w) : ∀ r j g st, j + r + 1 = cnt' D w % 4 →
    AT2 A D c m S k b b1 b2 b3 d (cR1 s (pd b)) (fun g d ↦ (Sh D c b1 b2 b3 w (q0 + j) g ∧ g 61 = -BitVec.ofNat 64 (cnt' D w % 4) ∧ g 62 = -BitVec.ofNat 64 j ∧ g 63 = BitVec.ofNat 64 q0) ∧
      ShM A D c b1 b3 w s T (q0 + j) d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sR : Shape (L (pd b)) [(57, 8 * 1)] [(58, 8 * 1)] (cR1 s (pd b)) := sCut
  intro r
  induction r with
  | zero | succ r ih =>
    intro j g st hj hA
    obtain ⟨⟨hP, q61, q62, q63⟩, hM⟩ := hA.p.p
    obtain ⟨hx, ho⟩ := hP.regs h (N := 1) (by omega) (by decide)
    have r23 : ((cR1 s (pd b)).regions g)[23]? = some (g 58, 8 * 1) := sR.own_get (i := 0) rfl g
    have hlim := limOk (o := 0) r23 (Nat.le_refl _)
    have e62 : (subS (v 62) (.lit 1)).eval ((cR1 s (pd b)).envAt k g st.data) = -BitVec.ofNat 64 (j + 1) := by
      show BinOp.apply .sub .W64 (g 62) (BitVec.ofNat 64 1) = _
      rw [sub64, q62, BitVec.ofNat_add]; bv_omega
    have now : nowS.eval ((cR1 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q0 + j + 1) := by
      show BinOp.apply .sub .W64 (g 63) ((subS (v 62) (.lit 1)).eval _) = _
      rw [sub64, e62, q63, Nat.add_assoc, BitVec.ofNat_add q0]; bv_omega
    have cm : more1.eval ((cR1 s (pd b)).envAt k g st.data) = !decide (cnt' D w % 4 = j + 1) := by
      show (!(eqS (v 61) (subS (v 62) (.lit 1))).eval _) = _
      rw [ev_eq, e62]
      refine congrArg (!·) (decide_eq_decide.mpr ?_)
      show g 61 = _ ↔ _
      rw [q61]
      exact ⟨fun e ↦ ofNat_inj (by omega) (by omega) (BitVec.neg_inj.mp e), fun e ↦ by rw [e]⟩
    have cf : few1.eval ((cR1 s (pd b)).envAt k g st.data) = decide (4 ≤ cnt' D w - q0) :=
      Eq.trans (le_eval (neg_eval (s := v 63) (s' := v 54) (x := q0) (y := cnt' D w) q63 hP.g54 (by omega) (by omega)) (y := 2 ^ 64 - 4) rfl (by omega) (by decide)) (decide_eq_decide.mpr (by omega))
    have turn := fun {SS : SState} {st' : MachineState} hm hst hk ↦ hP.turn (st' := st') (SS := SS) h hs sR hA (N := 1) (by omega) hM hm hst hk
    refine C.run sR hA hx ho (kR1 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, c2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, c2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩ <;>
      obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck <;> have c1 := cm.symm.trans c1
    · first
      | (exfalso; simp at c1; omega)
      | have q57 : (Sym.ptr 22 8).eval ((cR1 s (pd b)).envAt k g st.data) = b2.1 + BitVec.ofNat 64 (8 * (q0 + (j + 1))) := by
          show g 57 + BitVec.ofNat 64 8 = _
          rw [hP.g57, add_ofNat_add]; rfl
        have q58 : (Sym.ptr 23 8).eval ((cR1 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (q0 + (j + 1))) := by
          show g 58 + BitVec.ofNat 64 8 = _
          rw [hP.g58, add_ofNat_add]; rfl
        have hP' : Sh D c b1 b2 b3 w (q0 + (j + 1)) (gOf [(57, .ptr 22 8), (58, .ptr 23 8), (62, subS (v 62) (.lit 1))] ((cR1 s (pd b)).envAt k g st.data)) :=
          ⟨hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, q57, q58⟩
        obtain ⟨hx', ho'⟩ := hP'.regs h (N := 1) (by omega) (by decide)
        exact Exists.elim (C.to hA sR ho sR hm hpc h3 hlim hx' ho' (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hP', q61, e62, q63⟩, turn hm h4 hk⟩) fun g' h' ↦
          ih (j + 1) g' st' (by omega) h'
    · have c1 : cnt' D w % 4 = j + 1 := by simpa using c1
      have c2 := of_decide_eq_false (cf.symm.trans c2)
      have en : cnt' D w = q0 + j + 1 := by omega
      exact .done _ (goK C hA sR ho hm hpc h3 hlim (hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi) (now.trans (by rw [en]))
        (Eq.trans (sub_eval now (y := 1) rfl (by omega) (by omega)) (by rw [en])) fun hk ↦ by rw [en]; exact turn hm h4 hk)
    · have c1 : cnt' D w % 4 = j + 1 := by simpa using c1
      have c2 := of_decide_eq_true (cf.symm.trans c2)
      exact goR2 hp h hs hA sR ho hm hpc h3 hlim hP.toBk now (by omega) (by omega) fun hk ↦ turn hm h4 hk

/-- **The edges that leave the vector loops** with `q` nonzeros done, and some left. -/
theorem qdone {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g)
    {lim : List (Nat × Nat × Nat)} {qS : Sym} (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hB : Bk D c b1 b2 b3 w g) (hqS : qS.eval (X.envAt k g st.data) = BitVec.ofNat 64 q) (hq : q < cnt' D w) (h4 : q % 4 = 0) {cs : List (SBool × Bool)} {y : SState → Bool}
    (mem : ∀ (SS : SState) (st' : MachineState), Match (X.envAt k g st.data) SS st'.data → y SS = true →
      (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → ShM A D c b1 b3 w s T q st'.data.dmem) :
    AllE (EdOk (X.envAt k g st.data) k (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T)) (quadDone s (pd b) X qS cs lim y) := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have a3 : (Sym.bin .and .W64 (v 54) (.lit 3)).eval (X.envAt k g st.data) = BitVec.ofNat 64 (cnt' D w % 4) := by
    show BinOp.apply .and .W64 (g 54) (BitVec.ofNat 64 3) = _
    rw [and64, hB.g54, and_3]
  have cq : quad.eval (X.envAt k g st.data) = decide (cnt' D w % 4 = 0) := eq_eval a3 (y := 0) rfl (by omega) (by decide)
  have cd : (doneS qS).eval (X.envAt k g st.data) = decide (cnt' D w - q < 4) :=
    (gt_eval (neg_eval (s' := v 54) hqS hB.g54 hq (by omega)) (y := 2 ^ 64 - 4) rfl (by omega) (by decide)).trans (decide_eq_decide.mpr (by omega))
  refine ⟨⟨trivial, fun hc ↦ ?_⟩, ⟨trivial, fun hc SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun hc SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have c1 := of_decide_eq_true (cq.symm.trans (hc.mem (quad, true) (by simp [failE])))
    have c2 := of_decide_eq_true (cd.symm.trans (hc.mem (doneS qS, true) (by simp [failE])))
    omega
  · obtain ⟨h3, h5⟩ := (Bool.and_eq_true _ _).mp hck
    have c1 := of_decide_eq_true (cq.symm.trans (hc.mem (quad, true) (by simp [Ed.to])))
    exact goR2 hp h hs hA sX hoX hm hpc h3 hlim hB hqS hq (by omega) (mem SS st' hm h5)
  · obtain ⟨h3, h5⟩ := (Bool.and_eq_true _ _).mp hck
    have c1 := of_decide_eq_false (cq.symm.trans (hc.mem (quad, false) (by simp [Ed.to])))
    have sR : Shape (L (pd b)) [(57, 8 * 1)] [(58, 8 * 1)] (cR1 s (pd b)) := sCut
    have hP' : Sh D c b1 b2 b3 w (q + 0) (gOf (σ1 qS) (X.envAt k g st.data)) := ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, word_eval (j := 51) hB.g51 hqS, word_eval (j := 52) hB.g52 hqS⟩
    obtain ⟨hx', ho'⟩ := hP'.regs h (N := 1) (by omega) (by decide)
    refine Exists.elim (C.to hA sX hoX sR hm hpc h3 hlim hx' ho' (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hP', ?_, rfl, hqS⟩, mem SS st' hm h5 hk⟩) fun g' h' ↦
      r1loop hp h hs h4 (by omega) (cnt' D w % 4 - 1) 0 g' st' (by omega) h'
    show UnOp.apply .neg .W64 ((Sym.bin .and .W64 (v 54) (.lit 3)).eval (X.envAt k g st.data)) = _
    rw [a3]; simp [UnOp.apply, low, ext]

/-- **Four at a turn.** -/
theorem r4loop : ∀ r q g st, q % 4 = 0 → q + 4 * (r + 1) = cnt' D w / 4 * 4 →
    AT2 A D c m S k b b1 b2 b3 d (cR4 s (pd b)) (fun g d ↦ (Sh D c b1 b2 b3 w q g ∧ g 60 = BitVec.ofNat 64 q ∧ g 61 = BitVec.ofNat 64 (cnt' D w / 4 * 4)) ∧ ShM A D c b1 b3 w s T q d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sR : Shape (L (pd b)) [(57, 8 * 4)] [(58, 8 * 4)] (cR4 s (pd b)) := sCut
  intro r
  induction r with
  | zero | succ r ih =>
    intro q g st hq4 hq hA
    obtain ⟨⟨hP, q60, q61⟩, hM⟩ := hA.p.p
    obtain ⟨hx, ho⟩ := hP.regs h (N := 4) (by omega) (by decide)
    have r23 : ((cR4 s (pd b)).regions g)[23]? = some (g 58, 8 * 4) := sR.own_get (i := 0) rfl g
    have hlim := limOk (o := 0) r23 (Nat.le_refl _)
    have e60 : (addS (.lit 4) (v 60)).eval ((cR4 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q + 4) := Eq.trans (add_eval (s := .lit 4) (s' := v 60) rfl q60) (by rw [Nat.add_comm])
    have cm : (moreR 4).eval ((cR4 s (pd b)).envAt k g st.data) = !decide (cnt' D w / 4 * 4 = q + 4) := congrArg (!·) (eq_eval (s := v 61) q61 e60 (by omega) (by omega))
    have ca : allR.eval ((cR4 s (pd b)).envAt k g st.data) = !decide (cnt' D w = cnt' D w / 4 * 4) := congrArg (!·) (eq_eval (s := v 54) (s' := v 61) hP.g54 q61 (by omega) (by omega))
    have turn := fun {SS : SState} {st' : MachineState} hm hst hk ↦ hP.turn (st' := st') (SS := SS) h hs sR hA (N := 4) (by omega) hM hm hst hk
    by_cases el : cnt' D w / 4 * 4 = q + 4
    · refine C.run sR hA hx ho (kR4 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ ↦ ?_⟩, ⟨trivial, fun ⟨_, c2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ?_⟩
      · have c1 := cm.symm.trans c1; simp [el] at c1
      · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
        have c2 : cnt' D w = cnt' D w / 4 * 4 := by simpa using ca.symm.trans c2
        exact .done _ (goK C hA sR ho hm hpc h3 hlim (hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi) (q61.trans (by rw [← c2]))
          (Eq.trans (sub_eval (s := v 61) q61 (y := 1) rfl (by omega) (by omega)) (by rw [← c2])) fun hk ↦ by rw [show cnt' D w = q + 4 by omega]; exact turn hm h4 hk)
      · by_cases c2 : cnt' D w = cnt' D w / 4 * 4
        · exact .dead (c := (allR, true)) ⟨⟨⟨_, rfl⟩, by simp [failE]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, trivial⟩ (ca.trans (by simp [← c2]))
        · exact qdone hp h hs hA sR ho hlim hP.toBk (qS := v 61) q61 (by omega) (by omega) fun SS st' hm h4 hk ↦ by rw [el]; exact turn hm h4 hk
    · first
      | (exfalso; omega)
      | refine C.run sR hA hx ho (kR4 b s hs) trivial ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, .dead (c := (moreR 4, false)) ⟨⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [failE]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, trivial⟩ (cm.trans (by simp [el]))⟩
        · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
          have q57 : (pl (v 57) 32).eval ((cR4 s (pd b)).envAt k g st.data) = b2.1 + BitVec.ofNat 64 (8 * (q + 4)) := by
            show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 57) = _
            rw [add64, hP.g57, BitVec.add_comm, add_ofNat_add]; rfl
          have q58 : (pl (v 58) 32).eval ((cR4 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (q + 4)) := by
            show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 58) = _
            rw [add64, hP.g58, BitVec.add_comm, add_ofNat_add]; rfl
          have hP' : Sh D c b1 b2 b3 w (q + 4) (gOf [(57, pl (v 57) 32), (58, pl (v 58) 32), (60, addS (.lit 4) (v 60))] ((cR4 s (pd b)).envAt k g st.data)) :=
            ⟨hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, q57, q58⟩
          obtain ⟨hx', ho'⟩ := hP'.regs h (N := 4) (by omega) (by decide)
          exact Exists.elim (C.to hA sR ho sR hm hpc h3 hlim hx' ho' (hP'.al sR (j := 52) (y := q + 4) (o := 0) hP'.g52 e60 (BitVec.add_zero _).symm e60) (fun _ hq ↦ by cases hq) fun hk ↦
            ⟨⟨hP', e60, q61⟩, turn hm h4 hk⟩) fun g' h' ↦ ih (q + 4) g' st' (by omega) (by omega) h'

/-- An edge to that loop, `q` nonzeros done. -/
theorem goR4 {X : Cut2} {rxA ownA : List (Nat × Nat)} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT2 A D c m S k b b1 b2 b3 d X P g st) (sX : Shape (L (pd b)) rxA ownA X)
    (hoX : OwnOk (fxOf (Fix2 A D b2) (fillW A D c) { m with dmem := d } S [b3, b1] d) ownA g) {SS : SState} (hm : Match (X.envAt k g st.data) SS st'.data) (hpc : st'.pc = Host.addrOf (k + 1752))
    {lim : List (Nat × Nat × Nat)} {qS : Sym} (hck : edge (L (pd b)) (σ4 qS) X (cR4 s (pd b)) SS lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (X.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hB : Bk D c b1 b2 b3 w g) (hqS : qS.eval (X.envAt k g st.data) = BitVec.ofNat 64 q) (hq : q + 4 ≤ cnt' D w) (h4 : q % 4 = 0)
    (mem : (∀ q, ¬ scratch m S q → ¬ InLim (X.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) → ShM A D c b1 b3 w s T q st'.data.dmem) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st' := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sR : Shape (L (pd b)) [(57, 8 * 4)] [(58, 8 * 4)] (cR4 s (pd b)) := sCut
  have hP' : Sh D c b1 b2 b3 w q (gOf (σ4 qS) (X.envAt k g st.data)) := ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, word_eval (j := 51) hB.g51 hqS, word_eval (j := 52) hB.g52 hqS⟩
  have e61 : gOf (σ4 qS) (X.envAt k g st.data) 61 = BitVec.ofNat 64 (cnt' D w / 4 * 4) := by
    show BinOp.apply .and .W64 (g 54) (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2)) = _
    rw [and64, hB.g54, and_hi _ (.inl rfl) (by omega)]; rfl
  obtain ⟨hx', ho'⟩ := hP'.regs h (N := 4) (by omega) (by decide)
  exact Exists.elim (C.to hA sX hoX sR hm hpc hck hlim hx' ho' (hP'.al sR (j := 52) (y := q) (o := 0) hP'.g52 hqS (BitVec.add_zero _).symm hqS) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hP', hqS, e61⟩, mem hk⟩)
    fun g' h' ↦ r4loop hp h hs ((cnt' D w / 4 * 4 - q) / 4 - 1) q g' st' h4 (by omega) h'

/-- **Sixteen at a turn.** -/
theorem r16loop : ∀ r q g st, q % 16 = 0 → q + 16 * (r + 1) = cnt' D w / 16 * 16 →
    AT2 A D c m S k b b1 b2 b3 d (cR16 s (pd b)) (fun g d ↦ (Sh D c b1 b2 b3 w q g ∧ g 60 = BitVec.ofNat 64 q ∧ g 61 = BitVec.ofNat 64 (cnt' D w / 16 * 16) ∧ g 66 = b3.1 + BitVec.ofNat 64 96) ∧
      ShM A D c b1 b3 w s T q d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st := by
  have hn := h.cnt.2.2.1
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sR : Shape (L (pd b)) [(57, 8 * 16)] [(58, 8 * 16)] (cR16 s (pd b)) := sCut
  intro r
  induction r with
  | zero | succ r ih =>
    intro q g st hq4 hq hA
    obtain ⟨⟨hP, q60, q61, q66⟩, hM⟩ := hA.p.p
    obtain ⟨hx, ho⟩ := hP.regs h (N := 16) (by omega) (by decide)
    have r23 : ((cR16 s (pd b)).regions g)[23]? = some (g 58, 8 * 16) := sR.own_get (i := 0) rfl g
    have hlim := limOk (o := 0) r23 (Nat.le_refl _)
    have e60 : (addS (.lit 16) (v 60)).eval ((cR16 s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (q + 16) := Eq.trans (add_eval (s := .lit 16) (s' := v 60) rfl q60) (by rw [Nat.add_comm])
    have cm : (moreR 16).eval ((cR16 s (pd b)).envAt k g st.data) = !decide (cnt' D w / 16 * 16 = q + 16) := congrArg (!·) (eq_eval (s := v 61) q61 e60 (by omega) (by omega))
    have ca : allR.eval ((cR16 s (pd b)).envAt k g st.data) = !decide (cnt' D w = cnt' D w / 16 * 16) := congrArg (!·) (eq_eval (s := v 54) (s' := v 61) hP.g54 q61 (by omega) (by omega))
    have turn := fun {SS : SState} {st' : MachineState} hm hst hk ↦ hP.turn (st' := st') (SS := SS) h hs sR hA (N := 16) (by omega) hM hm hst hk
    by_cases el : cnt' D w / 16 * 16 = q + 16
    · refine C.run sR hA hx ho (kR16 b s hs) trivial ⟨⟨trivial, fun ⟨c1, _⟩ ↦ ?_⟩, ⟨trivial, fun ⟨_, c2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨_, _, c3, _⟩ SS st' hm hck hpc ↦ ?_⟩, ?_⟩
      · have c1 := cm.symm.trans c1; simp [el] at c1
      · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
        have c2 : cnt' D w = cnt' D w / 16 * 16 := by simpa using ca.symm.trans c2
        exact .done _ (goK C hA sR ho hm hpc h3 hlim (hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi) (q61.trans (by rw [← c2]))
          (Eq.trans (sub_eval (s := v 61) q61 (y := 1) rfl (by omega) (by omega)) (by rw [← c2])) fun hk ↦ by rw [show cnt' D w = q + 16 by omega]; exact turn hm h4 hk)
      · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
        have c3 : ¬ cnt' D w % 16 < 4 := fun h4 ↦ by have := (low12_eval hP.g54 h4).symm.trans c3; cases this
        exact goR4 hp h hs hA sR ho hm hpc h3 hlim hP.toBk (qS := v 61) q61 (by omega) (by omega) fun hk ↦ by rw [el]; exact turn hm h4 hk
      · by_cases c2 : cnt' D w = cnt' D w / 16 * 16
        · exact .dead (c := (allR, true)) ⟨⟨⟨_, rfl⟩, by simp [failE]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, trivial⟩ (ca.trans (by simp [← c2]))
        · exact qdone hp h hs hA sR ho hlim hP.toBk (qS := v 61) q61 (by omega) (by omega) fun SS st' hm h4 hk ↦ by rw [el]; exact turn hm h4 hk
    · first
      | (exfalso; omega)
      | refine C.run sR hA hx ho (kR16 b s hs) trivial ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, .dead (c := (moreR 16, false)) ⟨⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [failE]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, ⟨⟨_, rfl⟩, by simp [Ed.to]⟩, trivial⟩ (cm.trans (by simp [el]))⟩
        · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
          have q57 : (pl (v 57) 128).eval ((cR16 s (pd b)).envAt k g st.data) = b2.1 + BitVec.ofNat 64 (8 * (q + 16)) := by
            show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (g 57) = _
            rw [add64, hP.g57, BitVec.add_comm, add_ofNat_add]; rfl
          have q58 : (pl (v 58) 128).eval ((cR16 s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (q + 16)) := by
            show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (g 58) = _
            rw [add64, hP.g58, BitVec.add_comm, add_ofNat_add]; rfl
          have hP' : Sh D c b1 b2 b3 w (q + 16) (gOf [(57, pl (v 57) 128), (58, pl (v 58) 128), (60, addS (.lit 16) (v 60))] ((cR16 s (pd b)).envAt k g st.data)) :=
            ⟨hP.toBk.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, q57, q58⟩
          obtain ⟨hx', ho'⟩ := hP'.regs h (N := 16) (by omega) (by decide)
          exact Exists.elim (C.to hA sR ho sR hm hpc h3 hlim hx' ho' (hP'.al sR (j := 66) (y := q + 16) (o := 96) q66 e60 (by
              rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 96)]; rfl) e60) (fun _ hq ↦ by cases hq) fun hk ↦
            ⟨⟨hP', e60, q61, q66⟩, turn hm h4 hk⟩) fun g' h' ↦ ih (q + 16) g' st' (by omega) (by omega) h'

/-- **The blocks of all nonzeros**, from the start of sparse step `s`. -/
theorem shift (hA : AT2 A D c m S k b b1 b2 b3 d (cT s (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtK A D c m S k b b1 b2 b3 d w s T) st := by
  have hc := h.cnt
  have C := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sT : Shape (L (pd b)) [] [] (cT s (pd b)) := sCut
  obtain ⟨hB, hM⟩ := hA.p.p
  have mem : ∀ {st' : MachineState}, (∀ q, ¬ scratch m S q → ¬ InLim ((cT s (pd b)).envAt k g st.data) [] q → st'.data.dmem.get? q = st.data.dmem.get? q) → ShM A D c b1 b3 w s T 0 st'.data.dmem :=
    fun hk ↦ ⟨hM.keep0 h hk, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have e0 : (Sym.lit 0).eval ((cT s (pd b)).envAt k g st.data) = BitVec.ofNat 64 0 := rfl
  refine C.run sT hA (by simp) noOwn (kT b s hs) ⟨?_, ?_, trivial⟩ (.app (.app (qdone hp h hs hA sT noOwn (by simp) hB e0 hc.2.1 rfl fun _ _ _ _ hk ↦ mem hk)
    (qdone hp h hs hA sT noOwn (by simp) hB e0 hc.2.1 rfl fun _ _ _ _ hk ↦ mem hk))
    ⟨⟨trivial, fun ⟨_, _, c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩)
  · exact (gt_eval (env := (cT s (pd b)).envAt k g st.data) (s := v 54) (s' := v 54) hB.g54 hB.g54 (by omega) (by omega)).trans (decide_eq_false (Nat.lt_irrefl _))
  · refine zero_eval.trans (decide_eq_false fun e ↦ ?_)
    have := ofNat_inj (b := 0) (by omega) (by decide) (hB.g54.symm.trans e); omega
  · have c1 : ¬ cnt' D w < 16 := by simpa using (congrArg (!·) (lt_eval (env := (cT s (pd b)).envAt k g st.data) (s := v 54) hB.g54 (y := 16) rfl (by omega) (by decide))).symm.trans c1
    have sR : Shape (L (pd b)) [(57, 8 * 16)] [(58, 8 * 16)] (cR16 s (pd b)) := sCut
    have q57 : g 51 = b2.1 + BitVec.ofNat 64 (8 * 0) := hB.g51.trans (BitVec.add_zero _).symm
    have q58 : g 52 = b3.1 + BitVec.ofNat 64 (8 * 0) := hB.g52.trans (BitVec.add_zero _).symm
    have hP' : Sh D c b1 b2 b3 w 0 (gOf σ16 ((cT s (pd b)).envAt k g st.data)) := ⟨hB.of fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi, q57, q58⟩
    have e61 : gOf σ16 ((cT s (pd b)).envAt k g st.data) 61 = BitVec.ofNat 64 (cnt' D w / 16 * 16) := by
      show BinOp.apply .and .W64 (g 54) (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4)) = _
      rw [and64, hB.g54, and_hi _ (.inr rfl) (by omega)]; rfl
    have e66 : gOf σ16 ((cT s (pd b)).envAt k g st.data) 66 = b3.1 + BitVec.ofNat 64 96 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 52) = _
      rw [add64, hB.g52, BitVec.add_comm]
    obtain ⟨hx', ho'⟩ := hP'.regs h (N := 16) (by omega) (by decide)
    exact Exists.elim (C.to hA sT noOwn sR hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hx' ho' (hP'.al sR (j := 66) (y := 0) (o := 96) e66 rfl (by rw [BitVec.add_zero, BitVec.add_zero]; rfl) rfl)
      (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hP', rfl, e61, e66⟩, mem hk⟩) fun g' h' ↦ r16loop hp h hs (cnt' D w / 16 - 1) 0 g' st' rfl (by omega) h'
  · have c1 : ¬ cnt' D w < 4 := of_decide_eq_false ((lt_eval (env := (cT s (pd b)).envAt k g st.data) (s := v 54) hB.g54 (y := 4) rfl (by omega) (by decide)).symm.trans c1)
    exact goR4 hp h hs hA sT noOwn hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) hB e0 (by omega) rfl mem

end

#guard_axioms shift

end

end

end ProverX64V3Clmul.Whir.FillStrips
