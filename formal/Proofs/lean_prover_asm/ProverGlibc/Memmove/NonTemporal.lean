module

public import ProverGlibc.Memmove.Choose
public import ProverGlibc.Memmove.At
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# The non-temporal loops

For long copies of strings that are apart. The first 64 bytes are stored, and the destination is aligned to 64 at the offset `b`. Then blocks of two or of four pages are copied: a pass of the
inner loop copies 128 bytes in each page of the block. The rest, less than a block, is copied 128 bytes at a time, and the last 128 bytes once more. Which of the two block sizes the code takes
does not matter for the result, so the proofs do not read the test.

- `tail`: the rest, the same code after both loops.
- `inner_loop`: the inner loop, for any number of pages; `close` its end; `outer_loop` the blocks.
- `nt`: the whole path.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

public section

vec_ops o215 := code 215 3
sym_walk w218 := run code jt [303, 235] 218 gprInit
-- blocks of two pages
sym_walk w235 := run code jt [237] 235 gprInit
vec_ops o237 := code 237 16
sym_walk w253 := run code jt [254] 253 gprInit
vec_ops o254 := code 254 8
sym_walk w262 := run code jt [237, 265] 262 gprInit
sym_walk w265 := run code jt [235, 269] 265 gprInit
-- the rest
vec_ops o269 := code 269 1
sym_walk w270 := run code jt [273, 291] 270 gprInit
vec_ops o273 := code 273 8
sym_walk w281 := run code jt [283] 281 gprInit
vec_ops o283 := code 283 4
sym_walk w287 := run code jt [273, 291] 287 gprInit
vec_ops o291 := code 291 8
-- blocks of four pages
sym_walk w303 := run code jt [307] 303 gprInit
sym_walk w307 := run code jt [309] 307 gprInit
vec_ops o309 := code 309 24
sym_walk w333 := run code jt [334] 333 gprInit
vec_ops o334 := code 334 16
sym_walk w350 := run code jt [309, 353] 350 gprInit
sym_walk w353 := run code jt [307, 357] 353 gprInit
-- the rest once more
sym_walk w358 := run code jt [361, 379] 358 gprInit
sym_walk w369 := run code jt [371] 369 gprInit
sym_walk w375 := run code jt [361, 379] 375 gprInit

/-! ## 32-bit arithmetic -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem lo32 (x : BitVec 64) : (low .W32 x).toNat = x.toNat % 2 ^ 32 := toNat_low .W32 x

omit [Kraken.Labels] in
theorem ex32 (x : BitVec 32) : (ext .W32 x).toNat = x.toNat := by
  show (x.setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem sub32 (a b : Sym) : ((Sym.bin .sub .W32 a b).eval env).toNat = (2 ^ 32 - (b.eval env).toNat % 2 ^ 32 + (a.eval env).toNat % 2 ^ 32) % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env) - low .W32 (b.eval env))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_sub _ _).trans ?_
  rw [lo32, lo32]

theorem add32 (a b : Sym) : ((Sym.bin .add .W32 a b).eval env).toNat = ((a.eval env).toNat % 2 ^ 32 + (b.eval env).toNat % 2 ^ 32) % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env) + low .W32 (b.eval env))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_add _ _).trans ?_
  rw [lo32, lo32]

theorem and32 (a : Sym) (b : Nat) (hb : b ≤ 32) : ((Sym.bin .and .W32 a (.lit (2 ^ b - 1))).eval env).toNat = (a.eval env).toNat % 2 ^ b := by
  have hp : 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
  have h0 : 0 < 2 ^ b := Nat.two_pow_pos b
  show (ext .W32 (low .W32 (a.eval env) &&& low .W32 (BitVec.ofNat 64 (2 ^ b - 1)))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_and _ _).trans ?_
  rw [lo32, lo32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ b - 1) (by omega), Nat.mod_eq_of_lt (a := 2 ^ b - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]

theorem shr64 (a : Sym) (c : Nat) (hc : shiftCount .W64 (BitVec.ofNat 64 c) = c) : ((Sym.bin .shr .W64 a (.lit c)).eval env).toNat = (a.eval env).toNat / 2 ^ c := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hc]
  show ((a.eval env) >>> c).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem jbe32 (a b : Sym) : ((SBool.cmp .ult .W32 a b).or (.cmp .eq .W32 a b)).eval env = decide ((a.eval env).toNat % 2 ^ 32 ≤ (b.eval env).toNat % 2 ^ 32) := by
  rw [Bool.eq_iff_iff]
  show (decide ((low .W32 (a.eval env)).toNat < (low .W32 (b.eval env)).toNat) || (low .W32 (a.eval env) == low .W32 (b.eval env))) = true ↔ _
  rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, lo32, lo32, decide_eq_true_eq]
  omega

theorem ja32 (a b : Sym) : ((SBool.cmp .ult .W32 a b).not.and (SBool.cmp .eq .W32 a b).not).eval env = decide ((b.eval env).toNat % 2 ^ 32 < (a.eval env).toNat % 2 ^ 32) := by
  rw [Bool.eq_iff_iff]
  show (!decide ((low .W32 (a.eval env)).toNat < (low .W32 (b.eval env)).toNat) && !(low .W32 (a.eval env) == low .W32 (b.eval env))) = true ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, lo32, lo32, decide_eq_true_eq]
  omega

theorem jne32 (a : Sym) : ((SBool.cmp .eq .W32 a (.lit 0)).not).eval env = decide ((a.eval env).toNat % 2 ^ 32 ≠ 0) := by
  rw [Bool.eq_iff_iff]
  show (!(low .W32 (a.eval env) == low .W32 (0#64))) = true ↔ _
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, lo32, lo32, decide_eq_true_eq]
  exact Iff.rfl

theorem jne64 (a : Sym) : ((SBool.cmp .eq .W64 a (.lit 0)).not).eval env = decide ((a.eval env).toNat ≠ 0) := by
  rw [Bool.eq_iff_iff]
  show (!(low .W64 (a.eval env) == low .W64 (0#64))) = true ↔ _
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, low_W64, low_W64, ← BitVec.toNat_inj, decide_eq_true_eq]
  exact Iff.rfl

end

/-- A small number in a register. -/
theorem num_of {F : Frame} {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = (Val.num (n : Int)).val F := by
  subst h
  show x = BitVec.ofInt 64 (x.toNat : Int)
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem of_num {F : Frame} {x : BitVec 64} {n : Nat} (h : x = (Val.num (n : Int)).val F) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h]
  show (BitVec.ofInt 64 (n : Int)).toNat = n
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

variable [Host] {k : Nat} {m : MachineData}

omit [Host] in
/-- A register that a stretch keeps. -/
theorem kreg [Kraken.Labels] {d : MachineData} {S : SState} {g : Reg64 → BitVec 64} (hg : ∀ r v, S.reg r = some v → g r = v.eval (Env.ofMachine d [])) {r : Reg64} (h : S.reg r = some (.reg r)) {x : BitVec 64}
    (h' : d.regs.get64 r = x) : g r = x := (hg _ _ h).trans h'

/-! ## The rest -/

/-- The registers in the rest. -/
@[expose] def ρt (q : Int) (r : Nat) : Roles := [(.rsi, .src q), (.rdi, .dst q), (.rdx, .num r)]

/-- The last 128 bytes. -/
theorem tail_end (hp : Placed code k) (he : Entry m) (hA : ApartOk m) {t : Nat} (ht : t = 269 ∨ t = 357) {V : OHeld} {q : Int} {r : Nat} (hq : q + r = (F m).n) (hr : r ≤ 128)
    (hn : 256 < (F m).n) {st : MachineState} (h : At m k (t + 22) (ρt q r) V (fun j ↦ 0 ≤ j ∧ j < q) st) : Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  have hS := he.ok.wrapS
  unfold ApartOk at hA
  have e1 : ((code.drop (t + 22)).take 8).mapM vop = some o291 := by
    rcases ht with rfl | rfl
    · exact o291.eq
    · decide +kernel
  have e2 : (code.drop (t + 22 + 8)).take 2 = vzRet := by rcases ht with rfl | rfl <;> decide +kernel
  refine h.ops hp he e1 rfl ?_ fun st1 _ h1 ↦ h1.done hp he e2 fun j j0 j1 ↦ ?_
  · offs [o291, ρt]
  · offs [o291, ρt]

/-- The loop over the rest. -/
theorem tail_loop (hp : Placed code k) (he : Entry m) (hA : ApartOk m) {t : Nat} (ht : t = 269 ∨ t = 357) (hn : 256 < (F m).n) : ∀ (N : Nat) {V : OHeld} {q : Int} {r : Nat} {st : MachineState},
    r ≤ N → q + r = (F m).n → 64 ≤ q → 128 < r → r < 2 ^ 14 → ((F m).D.toNat + q) % 32 = 0 → At m k (t + 4) (ρt q r) V (fun j ↦ 0 ≤ j ∧ j < q) st → Eventually (step1 Host.exe) (Post m) st
  | 0, _, _, _, _, hN, _, _, h1, _, _, _ => by omega
  | N + 1, V, q, r, st, hN, hq, h64, h1, h2, hal, h => by
    have hD := he.ok.wrapD
    have hS := he.ok.wrapS
    have hA' := hA
    unfold ApartOk at hA'
    have e1 : ((code.drop (t + 4)).take 8).mapM vop = some o273 := by
      rcases ht with rfl | rfl
      · exact o273.eq
      · decide +kernel
    have e2 : ((code.drop (t + 14)).take 4).mapM vop = some o283 := by
      rcases ht with rfl | rfl
      · exact o283.eq
      · decide +kernel
    have e3 : run code jt [t + 14] (t + 12) gprInit = some [⟨[], w281.S0, .at (t + 14)⟩] := by
      rcases ht with rfl | rfl
      · exact w281
      · exact w369
    refine h.ops hp he e1 rfl ?_ fun st1 _ h1' ↦ ?_
    · offs [o273, ρt]
    refine At.walk (ρ' := [(.rsi, .src (q + 128)), (.rdi, .dst q), (.rdx, .num ((r - 128 : Nat) : Int))]) h1' hp e3 (by decide) (fun g hg ↦ ?_) fun st2 h2' ↦ ?_
    · obtain ⟨g1, g2, g3, -⟩ := h1'.roles
      dsimp only at g1 g2 g3
      refine ⟨?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · role [g1]
      · exact g2
      · refine num_of ?_
        have hx : ((Sym.reg .rdx).eval (Env.ofMachine st1.data [])).toNat = r := of_num g3 (by omega)
        rw [add32, hx, show ((Sym.lit 4294967168).eval (Env.ofMachine st1.data [])).toNat = 4294967168 from rfl]
        omega
    refine h2'.ops hp he e2 rfl ?_ fun st3 _ h3 ↦ ?_
    · offs [o273, o283, ρt]
    have hx : ((Sym.reg .rdx).eval (Env.ofMachine st3.data [])).toNat = r - 128 := of_num h3.roles.2.2.1 (by omega)
    have hlit : ((Sym.lit 128).eval (Env.ofMachine st3.data [])).toNat = 128 := rfl
    have hρ : ∀ g : Reg64 → BitVec 64, (∀ r v, w287.S0.reg r = some v → g r = v.eval (Env.ofMachine st3.data [])) → Roles.Ok (F m) g (ρt (q + 128) (r - 128)) := fun g hg ↦ by
      obtain ⟨g1, g2, g3, -⟩ := h3.roles
      dsimp only at g1 g2 g3
      refine ⟨?_, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · exact g1
      · role [g2]
      · exact g3
    have hC : ∀ j, (0 ≤ j ∧ j < q + 128) ↔ ocopiedAfter [(.rsi, .src (q + 128)), (.rdi, .dst q), (.rdx, .num ((r - 128 : Nat) : Int))] o283 (ocopiedAfter (ρt q r) o273 fun j ↦ 0 ≤ j ∧ j < q) j := fun j ↦ by
      offs [o273, o283, ρt]
    have e4 : run code jt [t + 4, t + 22] (t + 18) gprInit = some [⟨[(((SBool.cmp .ult .W32 (.reg .rdx) (.lit 128)).not.and (SBool.cmp .eq .W32 (.reg .rdx) (.lit 128)).not), true)], w287.S0, .at (t + 4)⟩,
      ⟨[(((SBool.cmp .ult .W32 (.reg .rdx) (.lit 128)).not.and (SBool.cmp .eq .W32 (.reg .rdx) (.lit 128)).not), false)], w287.S0, .at (t + 22)⟩] := by
      rcases ht with rfl | rfl
      · exact w287
      · exact w375
    refine At.branch (ρ' := ρt (q + 128) (r - 128)) h3 hp e4 (by decide) hρ (fun hc st4 h4 ↦ ?_) fun hc st4 h4 ↦ ?_
    all_goals
      rw [ja32, hx, hlit] at hc
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
      have h4 := h4.conv (V' := fun _ ↦ none) h4.roles (fun _ _ h ↦ nomatch h) hC
    · exact tail_loop hp he hA ht hn N (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h4
    · exact tail_end hp he hA ht (by omega) (by omega) hn h4

/-- **The rest**, less than a block. -/
theorem tail (hp : Placed code k) (he : Entry m) (hA : ApartOk m) {t : Nat} (ht : t = 269 ∨ t = 357) (hn : 256 < (F m).n) {V : OHeld} {q : Int} {r : Nat} {st : MachineState}
    (hq : q + r = (F m).n) (h64 : 64 ≤ q) (h2 : r < 2 ^ 14) (hal : ((F m).D.toNat + q) % 32 = 0) (h : At m k t (ρt q r) V (fun j ↦ 0 ≤ j ∧ j < q) st) : Eventually (step1 Host.exe) (Post m) st := by
  have e1 : ((code.drop t).take 1).mapM vop = some o269 := by
    rcases ht with rfl | rfl
    · exact o269.eq
    · decide +kernel
  have e4 : run code jt [t + 4, t + 22] (t + 1) gprInit = some [⟨[(((SBool.cmp .ult .W32 (.reg .rdx) (.lit 128)).or (SBool.cmp .eq .W32 (.reg .rdx) (.lit 128))), true)], w270.S0, .at (t + 22)⟩,
      ⟨[(((SBool.cmp .ult .W32 (.reg .rdx) (.lit 128)).or (SBool.cmp .eq .W32 (.reg .rdx) (.lit 128))), false)], w270.S0, .at (t + 4)⟩] := by
    rcases ht with rfl | rfl
    · exact w270
    · exact w358
  refine h.ops hp he e1 rfl ⟨trivial, trivial⟩ fun st1 _ h1 ↦ ?_
  have hx : ((Sym.reg .rdx).eval (Env.ofMachine st1.data [])).toNat = r := of_num h1.roles.2.2.1 (by omega)
  have hlit : ((Sym.lit 128).eval (Env.ofMachine st1.data [])).toNat = 128 := rfl
  refine At.branch (ρ' := ρt q r) h1 hp e4 (by decide) (fun g hg ↦ ⟨kreg hg rfl h1.roles.1, kreg hg rfl h1.roles.2.1, kreg hg rfl h1.roles.2.2.1, trivial⟩)
    (fun hc st2 h2 ↦ ?_) fun hc st2 h2 ↦ ?_
  all_goals
    rw [jbe32, hx, hlit] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · exact tail_end hp he hA ht hq (by omega) hn h2
  · exact tail_loop hp he hA ht hn r (Nat.le_refl _) hq h64 (by omega) (by omega) hal h2

/-! ## The blocks -/

/-- The registers at a block's start: the offset, the number of blocks left, the length of the rest. -/
@[expose] def ρo (q : Int) (t r : Nat) : Roles := [(.rsi, .src q), (.rdi, .dst q), (.r10, .num t), (.rdx, .num r)]

/-- What is copied before the block at `q`. -/
@[expose] def Cq (q j : Int) : Prop := 0 ≤ j ∧ (j < 64 ∨ j < q)

/-- **The inner loop**, at the offset `x` in each page. `Cin x` is what is copied then. -/
theorem inner_loop (hp : Placed code k) (he : Entry m) {ih ex nA nB : Nat} {oA oB : List VOp} (eA : ((code.drop ih).take nA).mapM vop = some oA) (lA : oA.length = nA)
    (w1 : run code jt [ih + nA + 1] (ih + nA) gprInit = some [⟨[], w253.S0, .at (ih + nA + 1)⟩]) (eB : ((code.drop (ih + nA + 1)).take nB).mapM vop = some oB) (lB : oB.length = nB)
    (w2 : run code jt [ih, ex] (ih + nA + 1 + nB) gprInit =
      some [⟨[((SBool.cmp .eq .W32 (.bin .sub .W32 (.reg .rcx) (.lit 1)) (.lit 0)).not, true)], w262.S0, .at ih⟩,
        ⟨[((SBool.cmp .eq .W32 (.bin .sub .W32 (.reg .rcx) (.lit 1)) (.lit 0)).not, false)], w262.S0, .at ex⟩])
    {q : Int} {t r : Nat} {Cin : Int → Int → Prop}
    (gA : ∀ x (c : Nat), 0 ≤ x → x + 128 ≤ 4096 → x % 128 = 0 → OGoods (F m) ((.rcx, .num c) :: ρo (q + x) t r) oA (fun _ ↦ none) (Cin x))
    (gB : ∀ x (c : Nat), 0 ≤ x → x + 128 ≤ 4096 → x % 128 = 0 → OGoods (F m) [(.rcx, .num c), (.rsi, .src (q + x + 128)), (.rdi, .dst (q + x)), (.r10, .num t), (.rdx, .num r)] oB
      (oheldAfter ((.rcx, .num c) :: ρo (q + x) t r) oA fun _ ↦ none) (ocopiedAfter ((.rcx, .num c) :: ρo (q + x) t r) oA (Cin x)))
    (gC : ∀ x (c : Nat) j, 0 ≤ x → (Cin (x + 128) j ↔ ocopiedAfter [(.rcx, .num c), (.rsi, .src (q + x + 128)), (.rdi, .dst (q + x)), (.r10, .num t), (.rdx, .num r)] oB
      (ocopiedAfter ((.rcx, .num c) :: ρo (q + x) t r) oA (Cin x)) j)) {R : MachineState → Prop}
    (hR : ∀ st', At m k ex (ρo (q + 4096) t r) (fun _ ↦ none) (Cin 4096) st' → Eventually (step1 Host.exe) R st') :
    ∀ (c : Nat) {x : Int} {V : OHeld} {st : MachineState}, 1 ≤ c → x + 128 * c = 4096 → 0 ≤ x → At m k ih ((.rcx, .num c) :: ρo (q + x) t r) V (Cin x) st → Eventually (step1 Host.exe) R st
  | 0, _, _, _, h1, _, _, _ => by omega
  | c + 1, x, V, st, _, hx, h0, h => by
    have h := h.conv (V' := fun _ ↦ none) h.roles (fun _ _ h ↦ nomatch h) fun _ ↦ Iff.rfl
    refine h.ops hp he eA lA (gA x _ h0 (by omega) (by omega)) fun st1 _ h1 ↦ ?_
    refine At.walk (ρ' := [(.rcx, .num ((c + 1 : Nat) : Int)), (.rsi, .src (q + x + 128)), (.rdi, .dst (q + x)), (.r10, .num t), (.rdx, .num r)]) h1 hp w1 (by decide) (fun g hg ↦ ?_) fun st2 h2 ↦ ?_
    · obtain ⟨g0, g1, g2, g3, g4, -⟩ := h1.roles
      dsimp only at g1
      refine ⟨kreg hg rfl g0, ?_, kreg hg rfl g2, kreg hg rfl g3, kreg hg rfl g4, trivial⟩
      dsimp only
      rw [hg _ _ rfl]
      role [g1]
    refine h2.ops hp he eB lB (gB x _ h0 (by omega) (by omega)) fun st3 _ h3 ↦ ?_
    have hc3 : ((Sym.reg .rcx).eval (Env.ofMachine st3.data [])).toNat = c + 1 := of_num h3.roles.1 (by omega)
    have hd : ((Sym.bin .sub .W32 (.reg .rcx) (.lit 1)).eval (Env.ofMachine st3.data [])).toNat = c := by
      rw [sub32, hc3, show ((Sym.lit 1).eval (Env.ofMachine st3.data [])).toNat = 1 from rfl]
      omega
    refine At.branch (ρ' := (.rcx, .num c) :: ρo (q + (x + 128)) t r) h3 hp w2 (by decide) (fun g hg ↦ ?_) (fun hc st4 h4 ↦ ?_) fun hc st4 h4 ↦ ?_
    · obtain ⟨-, g1, g2, g3, g4, -⟩ := h3.roles
      dsimp only at g1 g2
      refine ⟨?_, ?_, ?_, kreg hg rfl g3, kreg hg rfl g4, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · exact num_of hd
      · role [g1]
      · role [g2]
    all_goals
      rw [jne32, hd] at hc
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · exact inner_loop hp he eA lA w1 eB lB w2 gA gB gC hR c (by omega) (by omega) (by omega) (h4.conv h4.roles (fun _ _ h ↦ h) fun j ↦ gC x _ j h0)
    · obtain rfl : x = 3968 := by omega
      exact hR _ (h4.conv h4.roles.2 (fun _ _ h ↦ nomatch h) fun j ↦ gC 3968 _ j h0)

/-- The end of a block: the pointers pass the other pages, and one block less is left. -/
theorem close (hp : Placed code k) {ex oh t0 d : Nat} {S : SState} (hS : okS S = true)
    (w : run code jt [oh, t0] ex gprInit = some [⟨[((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r10) (.lit 1)) (.lit 0)).not, true)], S, .at oh⟩,
      ⟨[((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r10) (.lit 1)) (.lit 0)).not, false)], S, .at t0⟩])
    (s1 : S.reg .rsi = some (.bin .add .W64 (.lit d) (.reg .rsi))) (s2 : S.reg .rdi = some (.bin .add .W64 (.lit d) (.reg .rdi)))
    (s3 : S.reg .r10 = some (.bin .sub .W64 (.reg .r10) (.lit 1))) (s4 : S.reg .rdx = some (.reg .rdx))
    {q : Int} {t r : Nat} {V : OHeld} {C : Int → Prop} {st : MachineState} (h : At m k ex (ρo q (t + 1) r) V C st) (ht : t + 1 < 2 ^ 64) {R : MachineState → Prop}
    (h1 : t ≠ 0 → ∀ st', At m k oh (ρo (q + d) t r) V C st' → Eventually (step1 Host.exe) R st')
    (h2 : t = 0 → ∀ st', At m k t0 (ρt (q + d) r) V C st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hx : ((Sym.bin .sub .W64 (.reg .r10) (.lit 1)).eval (Env.ofMachine st.data [])).toNat = t := by
    have := of_num h.roles.2.2.1 ht
    dsimp only at this
    rw [ev_sub, ev_reg, ev_lit, Env.ofMachine_regs, BitVec.toNat_sub, this]
    simp only [BitVec.toNat_ofNat]
    omega
  refine At.branch (ρ' := ρo (q + d) t r) h hp w hS (fun g hg ↦ ?_) (fun hc st4 h4 ↦ ?_) fun hc st4 h4 ↦ ?_
  · obtain ⟨g1, g2, g3, g4, -⟩ := h.roles
    dsimp only at g1 g2
    refine ⟨?_, ?_, ?_, (hg _ _ s4).trans g4, trivial⟩ <;> dsimp only
    · rw [hg _ _ s1]; role [g1]
    · rw [hg _ _ s2]; role [g2]
    · rw [hg _ _ s3]; exact num_of hx
  all_goals
    rw [jne64, hx] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Classical.not_not] at hc
  · exact h1 hc _ h4
  · exact h2 hc _ ⟨h4.pc, h4.tr, ⟨h4.roles.1, h4.roles.2.1, h4.roles.2.2.2.1, trivial⟩, h4.inv⟩

/-- **The blocks.** `one` is one block of `B` bytes, from its start to the next. -/
theorem outer_loop {oh t0 B : Nat} (hB : 4096 ≤ B) (h32 : B % 32 = 0) {r : Nat}
    (one : ∀ {q : Int} {t : Nat} {V : OHeld} {st : MachineState}, 1 ≤ q → q + B * (t + 1) + r = (F m).n → ((F m).D.toNat + q) % 32 = 0 → At m k oh (ρo q (t + 1) r) V (Cq q) st →
      (t ≠ 0 → ∀ st', At m k oh (ρo (q + B) t r) (fun _ ↦ none) (Cq (q + B)) st' → Eventually (step1 Host.exe) (Post m) st') →
      (t = 0 → ∀ st', At m k t0 (ρt (q + B) r) (fun _ ↦ none) (Cq (q + B)) st' → Eventually (step1 Host.exe) (Post m) st') → Eventually (step1 Host.exe) (Post m) st)
    (hR : ∀ {q : Int} {st : MachineState}, q + r = (F m).n → 64 ≤ q → ((F m).D.toNat + q) % 32 = 0 → At m k t0 (ρt q r) (fun _ ↦ none) (fun j ↦ 0 ≤ j ∧ j < q) st → Eventually (step1 Host.exe) (Post m) st) :
    ∀ (t : Nat) {q : Int} {V : OHeld} {st : MachineState}, t ≠ 0 → 1 ≤ q → q + B * t + r = (F m).n → ((F m).D.toNat + q) % 32 = 0 → At m k oh (ρo q t r) V (Cq q) st →
      Eventually (step1 Host.exe) (Post m) st
  | 0, _, _, _, h, _, _, _, _ => absurd rfl h
  | t + 1, q, V, st, _, h1, h2, h3, h => by
    have e : (B : Int) * ((t + 1 : Nat) : Int) = B * t + B := by rw [Int.natCast_add, Int.mul_add]; simp
    refine one h1 (by rw [← h2]; simp) h3 h (fun ht st' h' ↦ ?_) fun ht st' h' ↦ ?_
    · exact outer_loop hB h32 one hR t ht (by omega) (by rw [e] at h2; omega) (by omega) h'
    · subst ht
      refine hR (by rw [e] at h2; simp at h2; omega) (by omega) (by omega) (h'.conv h'.roles (fun _ _ h ↦ h) fun j ↦ ?_)
      unfold Cq
      omega

/-- What the inner loop has copied in blocks of two pages. -/
@[expose] def C2 (q x j : Int) : Prop := (0 ≤ j ∧ (j < 64 ∨ j < q)) ∨ (q ≤ j ∧ j < q + x) ∨ (q + 4096 ≤ j ∧ j < q + 4096 + x)

/-- The same for blocks of four pages. -/
@[expose] def C4 (q x j : Int) : Prop :=
  (0 ≤ j ∧ (j < 64 ∨ j < q)) ∨ (q ≤ j ∧ j < q + x) ∨ (q + 4096 ≤ j ∧ j < q + 4096 + x) ∨ (q + 8192 ≤ j ∧ j < q + 8192 + x) ∨ (q + 12288 ≤ j ∧ j < q + 12288 + x)

/-- One block of two pages. -/
theorem block2 (hp : Placed code k) (he : Entry m) (hA : ApartOk m) {r : Nat} {q : Int} {t : Nat} {V : OHeld} {st : MachineState} (h1 : 1 ≤ q) (h2 : q + (8192 : Nat) * (t + 1) + r = (F m).n)
    (h3 : ((F m).D.toNat + q) % 32 = 0) (h : At m k 235 (ρo q (t + 1) r) V (Cq q) st) {R : MachineState → Prop}
    (r1 : t ≠ 0 → ∀ st', At m k 235 (ρo (q + (8192 : Nat)) t r) (fun _ ↦ none) (Cq (q + (8192 : Nat))) st' → Eventually (step1 Host.exe) R st')
    (r2 : t = 0 → ∀ st', At m k 269 (ρt (q + (8192 : Nat)) r) (fun _ ↦ none) (Cq (q + (8192 : Nat))) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hD := he.ok.wrapD
  have hS := he.ok.wrapS
  have hn : (F m).n < 2 ^ 64 := (reg m .rdx).isLt
  unfold ApartOk at hA
  have h2 : q + 8192 * t + 8192 + r = (F m).n := by omega
  refine At.walk (ρ' := (.rcx, .num (32 : Nat)) :: ρo (q + 0) (t + 1) r) h hp w235 (by decide) (fun g hg ↦ ?_) fun st1 h1' ↦ ?_
  · rw [Int.add_zero]
    exact ⟨num_of (by rw [hg .rcx _ rfl]; rfl), kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, kreg hg rfl h.roles.2.2.1, kreg hg rfl h.roles.2.2.2.1, trivial⟩
  refine inner_loop hp he (ih := 237) (nA := 16) (nB := 8) o237.eq rfl w253 o254.eq rfl w262 (Cin := C2 q) (fun x c x0 x1 x2 ↦ ?_) (fun x c x0 x1 x2 ↦ ?_) (fun x c j x0 ↦ ?_) (fun st2 h2' ↦ ?_)
    32 (by decide) (by decide) (Int.le_refl 0) (h1'.conv h1'.roles (fun _ _ h ↦ h) fun j ↦ by unfold C2 Cq; omega)
  · offs [o237, ρo, C2]
  · offs [o237, o254, ρo, C2]
  · offs [o237, o254, ρo, C2]
  · have hC : ∀ j, Cq (q + (8192 : Nat)) j ↔ C2 q 4096 j := fun j ↦ by unfold C2 Cq; omega
    have e : q + 4096 + (4096 : Nat) = q + (8192 : Nat) := by omega
    refine close hp (d := 4096) (by decide) w265 rfl rfl rfl rfl h2' (by omega) (fun ht st3 h3' ↦ r1 ht _ ?_) fun ht st3 h3' ↦ r2 ht _ ?_
    all_goals
      rw [e] at h3'
      exact h3'.conv h3'.roles (fun _ _ h ↦ h) hC

omit [Host] in
/-- The order in which the stores of one pass come. -/
theorem regroup {a p0 p1 p2 p3 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Prop} : (a ∨ (p0 ∨ c0 ∨ c1 ∨ c2 ∨ c3) ∨ (p1 ∨ c4 ∨ c5 ∨ c6 ∨ c7) ∨ (p2 ∨ c8 ∨ c9 ∨ c10 ∨ c11) ∨ (p3 ∨ c12 ∨ c13 ∨ c14 ∨ c15)) ↔
    ((((((((((((((((a ∨ p0 ∨ p1 ∨ p2 ∨ p3) ∨ c0) ∨ c1) ∨ c2) ∨ c3) ∨ c4) ∨ c5) ∨ c6) ∨ c7) ∨ c8) ∨ c9) ∨ c10) ∨ c11) ∨ c12) ∨ c13) ∨ c14) ∨ c15 := by
  constructor
  · rintro (h | (h | h | h | h | h) | (h | h | h | h | h) | (h | h | h | h | h) | (h | h | h | h | h)) <;> simp only [h, true_or, or_true]
  · intro h
    repeat' rcases h with h | h
    all_goals simp only [h, true_or, or_true]

/-- One block of four pages. -/
theorem block4 (hp : Placed code k) (he : Entry m) (hA : ApartOk m) {r : Nat} {q : Int} {t : Nat} {V : OHeld} {st : MachineState} (h1 : 1 ≤ q) (h2 : q + (16384 : Nat) * (t + 1) + r = (F m).n)
    (h3 : ((F m).D.toNat + q) % 32 = 0) (h : At m k 307 (ρo q (t + 1) r) V (Cq q) st) {R : MachineState → Prop}
    (r1 : t ≠ 0 → ∀ st', At m k 307 (ρo (q + (16384 : Nat)) t r) (fun _ ↦ none) (Cq (q + (16384 : Nat))) st' → Eventually (step1 Host.exe) R st')
    (r2 : t = 0 → ∀ st', At m k 357 (ρt (q + (16384 : Nat)) r) (fun _ ↦ none) (Cq (q + (16384 : Nat))) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hD := he.ok.wrapD
  have hS := he.ok.wrapS
  have hn : (F m).n < 2 ^ 64 := (reg m .rdx).isLt
  unfold ApartOk at hA
  have h2 : q + 16384 * t + 16384 + r = (F m).n := by omega
  refine At.walk (ρ' := (.rcx, .num (32 : Nat)) :: ρo (q + 0) (t + 1) r) h hp w307 (by decide) (fun g hg ↦ ?_) fun st1 h1' ↦ ?_
  · rw [Int.add_zero]
    exact ⟨num_of (by rw [hg .rcx _ rfl]; rfl), kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, kreg hg rfl h.roles.2.2.1, kreg hg rfl h.roles.2.2.2.1, trivial⟩
  refine inner_loop hp he (ih := 309) (nA := 24) (nB := 16) o309.eq rfl w333 o334.eq rfl w350 (Cin := C4 q) (fun x c x0 x1 x2 ↦ ?_) (fun x c x0 x1 x2 ↦ ?_) (fun x c j x0 ↦ ?_) (fun st2 h2' ↦ ?_)
    32 (by decide) (by decide) (Int.le_refl 0) (h1'.conv h1'.roles (fun _ _ h ↦ h) fun j ↦ by unfold C4 Cq; omega)
  · have hb : ∀ j, C4 q x j → 0 ≤ j ∧ j < (F m).n := fun j ↦ by unfold C4; omega
    offsets [o309, ρo]
    (repeat' apply And.intro) <;> first | omega | (intro j hj; have := hb j hj; omega)
  · offs [o309, o334, ρo]
  · offsets [o309, o334, ρo, C4]
    have p0 : (q ≤ j ∧ j < q + (x + 128)) ↔ (q ≤ j ∧ j < q + x) ∨ (q + x ≤ j ∧ j < q + x + 32) ∨ (q + x + 32 ≤ j ∧ j < q + x + 32 + 32) ∨ (q + x + 64 ≤ j ∧ j < q + x + 64 + 32) ∨ (q + x + 96 ≤ j ∧ j < q + x + 96 + 32) := by omega
    have p1 : (q + 4096 ≤ j ∧ j < q + 4096 + (x + 128)) ↔ (q + 4096 ≤ j ∧ j < q + 4096 + x) ∨ (q + x + 4096 ≤ j ∧ j < q + x + 4096 + 32) ∨ (q + x + 4128 ≤ j ∧ j < q + x + 4128 + 32) ∨ (q + x + 4160 ≤ j ∧ j < q + x + 4160 + 32) ∨ (q + x + 4192 ≤ j ∧ j < q + x + 4192 + 32) := by omega
    have p2 : (q + 8192 ≤ j ∧ j < q + 8192 + (x + 128)) ↔ (q + 8192 ≤ j ∧ j < q + 8192 + x) ∨ (q + x + 8192 ≤ j ∧ j < q + x + 8192 + 32) ∨ (q + x + 8224 ≤ j ∧ j < q + x + 8224 + 32) ∨ (q + x + 8256 ≤ j ∧ j < q + x + 8256 + 32) ∨ (q + x + 8288 ≤ j ∧ j < q + x + 8288 + 32) := by omega
    have p3 : (q + 12288 ≤ j ∧ j < q + 12288 + (x + 128)) ↔ (q + 12288 ≤ j ∧ j < q + 12288 + x) ∨ (q + x + 12288 ≤ j ∧ j < q + x + 12288 + 32) ∨ (q + x + 12320 ≤ j ∧ j < q + x + 12320 + 32) ∨ (q + x + 12352 ≤ j ∧ j < q + x + 12352 + 32) ∨ (q + x + 12384 ≤ j ∧ j < q + x + 12384 + 32) := by omega
    rw [p0, p1, p2, p3]
    exact regroup
  · have hC : ∀ j, Cq (q + (16384 : Nat)) j ↔ C4 q 4096 j := fun j ↦ by unfold C4 Cq; omega
    have e : q + 4096 + (12288 : Nat) = q + (16384 : Nat) := by omega
    refine close hp (d := 12288) (by decide) w353 rfl rfl rfl rfl h2' (by omega) (fun ht st3 h3' ↦ r1 ht _ ?_) fun ht st3 h3' ↦ r2 ht _ ?_
    all_goals
      rw [e] at h3'
      exact h3'.conv h3'.roles (fun _ _ h ↦ h) hC

/-! ## The whole path -/

/-- **The non-temporal path.** -/
theorem nt (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 215 st) (hA : ApartOk m) (hn : 0x4040 ≤ (F m).n) : Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  have hS := he.ok.wrapS
  have hnlt : (F m).n < 2 ^ 64 := (reg m .rdx).isLt
  have hA' := hA
  unfold ApartOk at hA'
  refine h.at.ops hp he o215.eq rfl ?_ fun st1 _ h1 ↦ ?_
  · offs [o215, ρ0, V0]
  -- the first multiple of 64 above the destination
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 64 - (F m).D.toNat % 64 := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : Nat, n' = (F m).n - b := ⟨_, rfl⟩
  obtain ⟨g1, g2, g3, -⟩ := h1.roles
  dsimp only at g1 g2 g3
  have e : (Sym.bin .sub .W64 (.bin .and .W64 (.reg .rdi) (.lit 63)) (.lit 64)).eval (Env.ofMachine st1.data []) = - BitVec.ofInt 64 b := by
    have : (Sym.bin .and .W64 (.reg .rdi) (.lit 63)).eval (Env.ofMachine st1.data []) = BitVec.ofNat 64 (64 - b) := by
      show ext .W64 (low .W64 (st1.data.regs.get64 .rdi) &&& low .W64 63#64) = _
      rw [g1, low_W64, low_W64, ext_W64, show (Val.dst 0).val (F m) = (F m).D from BitVec.add_zero _]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      show _ = (64 - b) % 2 ^ 64
      omega
    rw [ev_sub, this, ev_lit, BitVec.ofInt_natCast]
    bv_omega
  have rsi : (Sym.bin .sub .W64 (.reg .rsi) (.bin .sub .W64 (.bin .and .W64 (.reg .rdi) (.lit 63)) (.lit 64))).eval (Env.ofMachine st1.data []) = (Val.src b).val (F m) := by
    rw [ev_sub, e]
    role [g2]
  have rdi : (Sym.bin .sub .W64 (.reg .rdi) (.bin .sub .W64 (.bin .and .W64 (.reg .rdi) (.lit 63)) (.lit 64))).eval (Env.ofMachine st1.data []) = (Val.dst b).val (F m) := by
    rw [ev_sub, e]
    role [g1]
  have rdx : (Sym.bin .add .W64 (.bin .sub .W64 (.bin .and .W64 (.reg .rdi) (.lit 63)) (.lit 64)) (.reg .rdx)).eval (Env.ofMachine st1.data []) = (Val.num n').val (F m) := by
    rw [ev_add, e, hn', Int.ofNat_sub (by omega)]
    simp only [Int.sub_eq_add_neg]
    role [g3, BitVec.ofInt_neg]
  have rdx' := of_num rdx (by omega)
  have hC : ∀ j, Cq b j ↔ ocopiedAfter (ρ0 m) o215 (fun _ ↦ False) j := fun j ↦ by
    offs [o215, ρ0, Cq]
  have hal : ((F m).D.toNat + (b : Int)) % 32 = 0 := by omega
  have four : ∀ st2, At m k 303 (ρo b n' n') (fun _ ↦ none) (Cq b) st2 → Eventually (step1 Host.exe) (Post m) st2 := fun st2 h2 ↦ by
    have hx := of_num h2.roles.2.2.2.1 (by omega)
    have hy := of_num h2.roles.2.2.1 (by omega)
    dsimp only at hx hy
    refine At.walk (ρ' := ρo b (n' / 16384) (n' % 16384)) h2 hp w303 (by decide) (fun g hg ↦ ?_) fun st3 h3 ↦ ?_
    · refine ⟨kreg hg rfl h2.roles.1, kreg hg rfl h2.roles.2.1, ?_, ?_, trivial⟩ <;> dsimp only <;> rw [hg _ _ rfl]
      · refine num_of ?_
        refine (shr64 (.reg .r10) 14 (by decide)).trans ?_
        show (st2.data.regs.get64 .r10).toNat / _ = _
        rw [hy]
      · refine num_of ?_
        refine (and32 (.reg .rdx) 14 (by decide)).trans ?_
        show (st2.data.regs.get64 .rdx).toNat % _ = _
        rw [hx]
    exact outer_loop (B := 16384) (by decide) (by decide) (fun q1 q2 q3 h r1 r2 ↦ block4 hp he hA q1 q2 q3 h r1 r2)
      (fun q1 q2 q3 h ↦ tail hp he hA (.inr rfl) (by omega) q1 q2 (Nat.mod_lt _ (by decide)) q3 h) (n' / 16384) (by omega) (by omega) (by omega) hal h3
  refine walk0 hp w218 (by decide) ⟨trivial, trivial, trivial, trivial⟩ h1.pc ⟨fun st2 h2 hq ↦ ?_, fun st2 h2 hq ↦ ?_, fun st2 h2 hq ↦ ?_, trivial⟩
  · exact four _ ⟨h2.2.2, h1.tr.walk rfl h2.1 (by decide) hq.df,
      ⟨(h2.1.regs _ _ rfl).trans rsi, (h2.1.regs _ _ rfl).trans rdi, (h2.1.regs _ _ rfl).trans rdx, (h2.1.regs _ _ rfl).trans rdx, trivial⟩,
      (h1.inv.quiet hq).conv (fun _ _ h ↦ nomatch h) hC⟩
  · exact four _ ⟨h2.2.2, h1.tr.walk rfl h2.1 (by decide) hq.df,
      ⟨(h2.1.regs _ _ rfl).trans rsi, (h2.1.regs _ _ rfl).trans rdi, (h2.1.regs _ _ rfl).trans rdx, (h2.1.regs _ _ rfl).trans rdx, trivial⟩,
      (h1.inv.quiet hq).conv (fun _ _ h ↦ nomatch h) hC⟩
  · have h3 : At m k 235 (ρo b (n' / 8192) (n' % 8192)) (fun _ ↦ none) (Cq b) st2 := by
      refine ⟨h2.2.2, h1.tr.walk rfl h2.1 (by decide) hq.df, ⟨(h2.1.regs _ _ rfl).trans rsi, (h2.1.regs _ _ rfl).trans rdi, ?_, ?_, trivial⟩, (h1.inv.quiet hq).conv (fun _ _ h ↦ nomatch h) hC⟩ <;>
        dsimp only <;> rw [h2.1.regs _ _ rfl]
      · refine num_of ?_
        refine (shr64 _ 13 (by decide)).trans ?_
        rw [rdx']
      · refine num_of ?_
        refine (and32 _ 13 (by decide)).trans ?_
        rw [rdx']
    exact outer_loop (B := 8192) (by decide) (by decide) (fun q1 q2 q3 h r1 r2 ↦ block2 hp he hA q1 q2 q3 h r1 r2)
      (fun q1 q2 q3 h ↦ tail hp he hA (.inl rfl) (by omega) q1 q2 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) q3 h) (n' / 8192) (by omega) (by omega) (by omega) hal h3

end

end ProverGlibc.Memmove
