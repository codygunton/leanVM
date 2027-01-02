module

public import ProverX64V3Clmul.Whir.Project.Calls
public import ProverX64V3Clmul.Whir.Project.Ac
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval

/-!
# The walk's memory: words and elements, and a call of another of the claim's functions

- `W8`: a word of memory by its bytes; `Els`: `n` elements of `E`, limb by limb. `load8`, `wrote8`: a walk's load and its store of such a word.
- `HAt.enter`: a function's entry is at its first cut.
- `Fx.sub`: a call of one of the claim's own functions. The callee holds the caller's blocks. `Eff.callSub`: what it did, for the caller.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off limb load_word wordAt_of_bytes)

@[expose] public section

/-- The word `v` is at `a`. -/
def W8 (d : DataMem) (a v : BitVec 64) : Prop := ∀ t < 8, d.get? (a + BitVec.ofNat 64 t) = some (NativeRustcX64.Sym.byteOf v t)

/-- **The elements `f 0` to `f (n - 1)` from `p` on.** -/
def Els (d : DataMem) (p : BitVec 64) (n : Nat) (f : Nat → E) : Prop := ∀ i < n, ∀ l < 3, W8 d (p + BitVec.ofNat 64 (24 * i + 8 * l)) (limb (f i) l)

/-- The value that a walk wrote at byte `o` of region `r`. -/
def wat (S : SState) (r o : Nat) : Sym := ((findWrite r o S.mem).getD (.lit 0, 0)).1

/-- A walk wrote a word at byte `o` of region `r`. -/
def wok (S : SState) (r o : Nat) : Bool := match findWrite r o S.mem with
  | some (_, 0) => true
  | _ => false

/-- The walk's writes to region `r` are whole words at multiples of eight. -/
def wal (S : SState) (r : Nat) : Bool := S.mem.all fun w ↦ !(Nat.beq w.r r) || (Nat.beq w.n 8 && Nat.beq (w.off % 8) 0)

/-- The entry's ghosts: the registers, the return address, the frame, and then `G`'s. -/
def g0 (x : Fx) (G : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 18 then fixedG x.m0 x.F j else G j

/-- **A call of one of the claim's functions** at `m`, with a frame of `F` bytes; it writes the bytes `W` of the caller's frame. -/
def Fx.sub (x : Fx) (m : MachineData) (F : Nat) (W : BitVec 64 → Prop) : Fx := ⟨x.c, x.old, m, x.S1 - x.F, F, W⟩

end

public section

/-! ## Words -/

section
variable {d d' : DataMem} {a b v : BitVec 64}

theorem W8.get {o : Nat} (h : W8 d (b + BitVec.ofNat 64 o) v) {t : Nat} (ht : t < 8) : d.get? (b + BitVec.ofNat 64 (o + t)) = some (NativeRustcX64.Sym.byteOf v t) := by
  rw [← shift_add]; exact h t ht

theorem W8.same (h : W8 d a v) (hs : ∀ t < 8, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) : W8 d' a v := fun t ht ↦ (hs t ht).trans (h t ht)

theorem W8.wordAt (h : W8 d a v) : WordAt d a 8 v.toNat := wordAt_of_bytes h

theorem W8.zero (h : W8 d (b + BitVec.ofNat 64 0) v) : W8 d b v := by rwa [show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b] at h

theorem W8.of_wordAt {n : Nat} (h : WordAt d a 8 n) : W8 d a (BitVec.ofNat 64 n) := fun _ ht ↦
  ChunkWalk.byte_of_word h (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (LibcWitness.WordAt.lt64 h)) ht

/-- **A walk's load of a word.** -/
theorem load8 [Kraken.Labels] {env : Env} {r o : Nat} (hb : env.base r = b) (h : W8 env.mem0 (b + BitVec.ofNat 64 o) v) : (Sym.load r o 8).eval env = v :=
  load_word (env := env) (by rw [hb]) h.wordAt

theorem findWrite_word {r o : Nat} (ho : o % 8 = 0) {v : Sym} : ∀ {ws : List Write}, (ws.all fun w ↦ !(Nat.beq w.r r) || (Nat.beq w.n 8 && Nat.beq (w.off % 8) 0)) = true →
    findWrite r o ws = some (v, 0) → ∀ t < 8, findWrite r (o + t) ws = some (v, t)
  | [], _, h, _, _ => by cases h
  | w :: ws, hw, h, t, ht => by
    rw [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨h1, h2⟩ := hw
    unfold findWrite at h ⊢
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Nat.beq_eq] at h1
    by_cases hr : w.r = r
    · obtain ⟨h3, h4⟩ := h1.resolve_left fun h ↦ by rw [hr] at h; simp at h
      by_cases hc : w.r = r ∧ w.off ≤ o ∧ o < w.off + w.n
      · rw [ite_eq_left hc] at h
        obtain ⟨rfl, h5⟩ := Prod.mk.inj (Option.some.inj h)
        rw [ite_eq_left (by omega), show o + t - w.off = t by omega]
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (by omega)]
        exact findWrite_word ho h2 h t ht
    · rw [ite_eq_right (by tauto)] at h ⊢
      exact findWrite_word ho h2 h t ht

/-- **A word that a walk wrote.** -/
theorem wrote8 [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o N : Nat} (hb : env.regions[r]? = some (b, N)) (hN : o + 8 ≤ N)
    (ho : o % 8 = 0) (hal : wal S r = true) (hok : wok S r o = true) : W8 m.dmem (b + BitVec.ofNat 64 o) ((wat S r o).eval env) := by
  unfold wok at hok
  unfold wat
  split at hok
  · rename_i v h
    intro t ht
    rw [shift_add, hm.mem r b N hb (o + t) (by omega), memByte, findWrite_word ho hal h t ht, h]; rfl
  · cases hok

theorem Els.same {p : BitVec 64} {n : Nat} {f : Nat → E} (h : Els d p n f) (hs : ∀ i < 24 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : Els d' p n f :=
  fun i hi l hl ↦ (h i hi l hl).same fun t ht ↦ by rw [shift_add]; exact hs _ (by omega)

theorem Els.congr {p : BitVec 64} {n : Nat} {f f' : Nat → E} (h : Els d p n f) (hs : ∀ i < n, f' i = f i) : Els d p n f' := fun i hi l hl ↦ by rw [hs i hi]; exact h i hi l hl

end

/-! ## Parts of blocks -/

theorem Bl.sub {new : List (BitVec 64 × Nat)} {b : BitVec 64} {n o n' : Nat} (h : Bl new b n) (ho : o + n' ≤ n) (h0 : 0 < n') : Bl new (b + BitVec.ofNat 64 o) n' := by
  obtain ⟨c, hc, o', rfl, h1, -⟩ := h
  exact ⟨c, hc, o' + o, by rw [shift_add], by omega, h0⟩

theorem Bl.sub0 {new : List (BitVec 64 × Nat)} {b : BitVec 64} {n n' : Nat} (h : Bl new b n) (ho : n' ≤ n) (h0 : 0 < n') : Bl new b n' := by
  have := Bl.sub h (o := 0) (n' := n') (by omega) h0
  rwa [show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b] at this

/-- The bytes of a part of a block. -/
theorem Bl.byte [Kraken.Labels] {x : Fx} {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp x new d) {b : BitVec 64} {n : Nat} (h : Bl new b n) :
    NoWrap b n ∧ ∀ q, InRange b n q → ∃ c ∈ new, InRange c.1 c.2 q := by
  obtain ⟨c, hc, h⟩ := h
  have hw := h.noWrap (hp.noWrap hc)
  refine ⟨hw, fun q hq ↦ ⟨c, hc, ?_⟩⟩
  have := (inRange_iff hw).1 hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range this.1 this.2
  exact h.in_ hi

theorem load1 [Kraken.Labels] {env : Env} {r o : Nat} {b : BitVec 64} {u : UInt8} (hb : env.base r = b) (h : env.mem0.get? (b + BitVec.ofNat 64 o) = some u) :
    (Sym.load r o 1).eval env = BitVec.ofNat 64 u.toNat := by
  have e : (List.range 1).map (fun i ↦ (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) = [u] := by
    rw [show List.range 1 = [0] from rfl, List.map_singleton, hb, Nat.add_zero, h]; rfl
  show env.load r o 1 = _
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, e]
  congr 1
  simp [Nat.ofBytes]

theorem not_inRange_of_apart {b b' : BitVec 64} {n n' : Nat} (h1 : NoWrap b n) (h2 : NoWrap b' n') (h : Apart b n b' n') {q : BitVec 64} (hq : InRange b n q) : ¬ InRange b' n' q := by
  rw [inRange_iff h1] at hq
  rw [inRange_iff h2]
  unfold Apart at h
  omega

theorem sub_range {b : BitVec 64} {n o : Nat} (hw : NoWrap b n) (ho : o < n) : InRange b n (b + BitVec.ofNat 64 o) := by
  rw [inRange_iff hw, toNat_off hw ho]; omega


/-! ## The entry -/

theorem g0_fixed (x : Fx) (G : Nat → BitVec 64) : Fixed x.m0 x.F (g0 x G) :=
  ⟨fun r ↦ by rw [g0, ite_eq_left (by cases r <;> decide)]; exact fixedG_reg _ _ r, rfl, BitVec.sub_add_cancel _ _⟩

/-- The registers of an entry's cut: RSP, the caller's registers, or a register whose value is known. -/
theorem HAt.enter [Host] {x : Fx} {k : Nat} {A : Cut2} {new : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {G : Nat → BitVec 64} (hx : Ok x) (hp : Hp x new x.m0)
    (hR : Regs x A new (g0 x G)) (hi : A.i = 0) (hv : A.vregs = [])
    (hr : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 (x.F : Nat)) ∨ p.2 = .var p.1.idx ∨ x.m0.regs.get64 p.1 = p.2.eval (A.envAt k (g0 x G) x.m0))
    (hw : ∀ w ∈ A.words, w = ⟨0, x.F, 8, .var 16⟩ ∨ ∀ i < w.n, x.m0.dmem.get? ((A.envAt k (g0 x G) x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (A.envAt k (g0 x G) x.m0)) i))
    (hl : ∀ p ∈ A.labels, (A.envAt k (g0 x G) x.m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec) (ha : AliasOk k A (g0 x G) x.m0) (hP : P (g0 x G) x.m0) :
    HAt x k A new P (g0 x G) ⟨x.m0, Host.addrOf k⟩ := by
  have hf := g0_fixed x G
  have hb0 : (A.envAt k (g0 x G) x.m0).regions[0]? = some (g0 x G 17, x.F + 8) := by show (A.regions _)[0]? = _; rw [Cut.regions_get, hR.fr]; rfl
  refine .start hx hf hp hR (by rw [hi]; rfl) (by rw [hv]; simp) (fun p hp ↦ ?_) (fun w hw' i hi ↦ ?_) hl ha (SameOutside.refl _ _) hP
  · rcases hr p hp with rfl | h | h
    · exact hf.base.symm.trans (eval_ptr hb0 x.F).symm
    · rw [h]; exact (hf.regs p.1).symm
    · exact h
  · rcases hw w hw' with rfl | hw
    · show x.m0.dmem.get? ((A.envAt k (g0 x G) x.m0).base 0 + BitVec.ofNat 64 (x.F + i)) = some (NativeRustcX64.Sym.byteOf (g0 x G 16) i)
      rw [Env.base_eq hb0, BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := hx.stk.2.2 (x.S1 + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact hw i hi

/-! ## A call of another function of the claim -/

section
variable [Kraken.Labels] {x : Fx} {m d' : MachineData} {F : Nat} {W : BitVec 64 → Prop} {new new' : List (BitVec 64 × Nat)}

theorem Ok.callSub (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hF : F + x.F ≤ x.S1) (h16 : F % 16 = 0) (hW : ∀ q, W q → x.Bd q) :
    Ok (x.sub m F W) := by
  have h1 := hx.rsp
  have h2 := hx.room
  have bd : ∀ {q}, x.Bd q → scratchRet x.m0 x.S1 q := fun hq ↦ (hx.scrR _).2 (by unfold Fx.Bd at hq; omega)
  have hS : x.S1 - x.F + x.F ≤ x.S1 := by omega
  obtain ⟨c1, c2⟩ := hx.callee hr hS hp
  refine ⟨c1, by show F ≤ x.S1 - x.F; omega, c2.1, h16, fun q hq ↦ hx.sub q ((hx.low hr hS).2 hq), fun q hq ↦ .inr (hx.sub q (bd (hW q hq))), fun q hq hs ↦ ?_, hx.rd, fun q hq ↦ ?_⟩
  · have e1 : (rspOf m).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
    have hs : scratchRet m (x.S1 - x.F) q := hs
    unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega), e1] at hs
    have := hW q hq
    unfold Fx.Bd at this
    omega
  · show (m.dmem.get? q).isSome
    exact hp.live hx (.inl hq)

/-- The callee holds the caller's blocks. -/
theorem Hp.callSub (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hW : ∀ q, W q → x.Bd q) : Hp (x.sub m F W) new m := by
  have h1 := hx.rsp
  have h2 := hx.room
  exact ⟨hp.df, fun q hq ↦ hp.stk q ((hx.low (Sg := x.S1 - x.F) hr (by omega)).2 hq), fun q hq ↦ hp.stk q ((hx.scrR _).2 (by have := hW q hq; unfold Fx.Bd at this; omega)), fun _ _ _ _ ↦ rfl,
    fun c hc ↦ { hp.blk c hc with }, hp.sep⟩

/-- **What the callee did, for the caller**: it keeps the blocks `new'`, and writes at most `W`, the slot of its return address, and the bytes `V` of blocks. -/
theorem Eff.callSub (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hW : ∀ q, W q → x.Bd q)
    (hq : Hp (x.sub m F W) new' d') (hsv : ∀ r, calleeSaved r = true → d'.regs.get64 r = m.regs.get64 r) {V : BitVec 64 → Prop}
    (hV : ∀ c ∈ new', ∀ q, InRange c.1 c.2 q → ¬ V q → d'.dmem.get? q = m.dmem.get? q) :
    Eff x new' new' m d' fun q ↦ InRange (rspOf m) 8 q ∨ W q ∨ V q := by
  have h1 := hx.rsp
  have h2 := hx.room
  have hS : x.S1 - x.F + x.F ≤ x.S1 := by omega
  have e1 : (rspOf m).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, toNat_sub (by omega)]
  have bd : ∀ {q}, x.Bd q → scratchRet x.m0 x.S1 q := fun hq ↦ (hx.scrR _).2 (by unfold Fx.Bd at hq; omega)
  have cs : ∀ {q}, scratchRet m (x.S1 - x.F) q → scratch m (x.S1 - x.F) q ∨ InRange (rspOf m) 8 q := fun {q} hq ↦ by
    unfold scratchRet at hq; unfold scratch
    rw [inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at hq ⊢
    rw [inRange_iff (by omega)]; omega
  have kp : ∀ {q}, AllocRd x.c.S x.c.R x.c.W x.c.mc x.old q → ¬ scratchRet m (x.S1 - x.F) q → ¬ W q → d'.dmem.get? q = m.dmem.get? q := fun h h3 h4 ↦ hq.kp _ h h3 h4
  have rs : ∀ {q}, scratchRet x.m0 x.S1 q → AllocRd x.c.S x.c.R x.c.W x.c.mc x.old q := fun h ↦ .inr (.inr (.inl (hx.sub _ h)))
  have rw : ∀ {q}, x.Wr q → AllocRd x.c.S x.c.R x.c.W x.c.mc x.old q := fun h ↦ (hx.wr _ h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  have nW : ∀ {q}, ¬ scratchRet x.m0 x.S1 q → ¬ W q := fun h h' ↦ h (bd (hW _ h'))
  have nS : ∀ {q}, ¬ scratchRet x.m0 x.S1 q → ¬ scratchRet m (x.S1 - x.F) q := fun h h' ↦ h ((hx.low hr hS).2 h')
  refine ⟨hsv, ⟨hq.df, fun q h ↦ ?_, fun q h ↦ ?_, fun q h h3 h4 ↦ (kp h (nS h3) (nW h3)).trans (hp.kp q h h3 h4), fun c hc ↦ { hq.blk c hc with }, hq.sep⟩, fun _ h ↦ h, fun q h hn ↦ ?_⟩
  · by_cases h3 : scratchRet m (x.S1 - x.F) q
    · exact hq.stk q h3
    · by_cases h4 : W q
      · exact hq.wr q h4
      · rw [kp (rs h) h3 h4]; exact hp.stk q h
  · rw [kp (rw h) (nS (hx.wrS q h)) (nW (hx.wrS q h))]; exact hp.wr q h
  · have h3 : ¬ InRange (rspOf m) 8 q := fun h' ↦ hn (.inl h')
    have h4 : ¬ W q := fun h' ↦ hn (.inr (.inl h'))
    rcases h with h | h | h | ⟨c, hc, h⟩
    · exact kp (rs (hx.fr h)) (fun h' ↦ (cs h').elim (fun h' ↦ ((hx.low hr hS).1 h').2 h) h3) h4
    · exact kp (h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))) (nS (hx.rd_off h).1) h4
    · exact kp (rw h) (nS (hx.wrS q h)) h4
    · exact hV c hc q h fun h' ↦ hn (.inr (.inr h'))

end

end

end ProverX64V3Clmul.Whir.Project.Walk
