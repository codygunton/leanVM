module

public import ProverGlibc.Memcmp.Large
public meta import ProverGlibc.Memcmp.Large
public meta import ProverGlibc.Frame
public meta import ProverGlibc.Text.Memcmp
import ProverAsm.Heavy

/-!
# Fewer than 32 bytes

`small`: where neither string has a load of 32 bytes over the end of a page, one comparison of 32 bytes, of whose mask the low `n` bits count (`one_load`); here the proof needs `Entry.page`. Else
two loads from each string, that together cover it: of 16 bytes (`small16`), or as numbers of 8 (`small8`), 4 (`small4`), or 2 and 1 bytes (`small2`).
-/

namespace ProverGlibc.Memcmp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memcmp

public section

sym_walk w198 := run code jt [200, 236, 246] 198 gprInit
sym_walk w200 := run code jt [205, 216] 200 gprInit
sym_walk w208 := run code jt [211, 49] 208 gprInit
sym_walk w211 := run code jt [212] 211 gprInit
sym_walk w216 := run code jt [218, 260] 216 gprInit
sym_walk w218 := run code jt [220, 250] 218 gprInit
sym_walk w220 := run code jt [222, 275] 220 gprInit
sym_walk w224 := run code jt [226] 224 gprInit
sym_walk w228 := run code jt [232, 244] 228 gprInit
sym_walk w238 := run code jt [239] 238 gprInit
sym_walk w246 := run code jt [247] 246 gprInit
sym_walk w252 := run code jt [244, 254] 252 gprInit
sym_walk w256 := run code jt [244, 258] 256 gprInit
sym_walk w263 := run code jt [265, 49] 263 gprInit
sym_walk w266 := run code jt [268] 266 gprInit
sym_walk w270 := run code jt [272, 49] 270 gprInit
sym_walk w277 := run code jt [281] 277 gprInit
sym_walk w283 := run code jt [286] 283 gprInit

/-! ## Numbers -/

section
variable [Kraken.Labels] {env : Env}

theorem or32 (a b : Sym) : ((Sym.bin .or .W32 a b).eval env).toNat = (a.eval env).toNat % 2 ^ 32 ||| (b.eval env).toNat % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env) ||| low .W32 (b.eval env))).toNat = _
  rw [ex32]
  refine (BitVec.toNat_or _ _).trans ?_
  rw [lo32, lo32]

theorem or64 (a b : Sym) : ((Sym.bin .or .W64 a b).eval env).toNat = (a.eval env).toNat ||| (b.eval env).toNat := by
  show (ext .W64 (low .W64 (a.eval env) ||| low .W64 (b.eval env))).toNat = _
  rw [low_W64, low_W64, ext_W64]
  exact BitVec.toNat_or _ _

theorem trunc32 (a : Sym) : ((Sym.un .trunc .W32 a).eval env).toNat = (a.eval env).toNat % 2 ^ 32 := by
  show (ext .W32 (low .W32 (a.eval env))).toNat = _
  rw [ex32, lo32]

/-- `bzhi`: the low `c` bits. -/
theorem bzhi32 (a b : Sym) {c : Nat} (hb : (b.eval env).toNat = c) (hc : c ≤ 32) : ((Sym.bin .bzhi .W32 a b).eval env).toNat = (a.eval env).toNat % 2 ^ c := by
  have h8 : (low .W8 (b.eval env)).toNat = c := by rw [toNat_low, hb]; simp only [Width.bits]; omega
  show (ext .W32 (((low .W32 (a.eval env)).setWidth (low .W8 (b.eval env)).toNat).setWidth 32)).toNat = _
  have hp : 2 ^ c ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hc
  have h0 := Nat.two_pow_pos c
  rw [ex32, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h8, lo32, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hc)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ h0) hp)

/-- `shl $32`. -/
theorem shl64 (a : Sym) (ha : (a.eval env).toNat < 2 ^ 32) : ((Sym.bin .shl .W64 a (.lit 32)).eval env).toNat = 2 ^ 32 * (a.eval env).toNat := by
  show (ext .W64 (low .W64 (a.eval env) <<< shiftCount .W64 (BitVec.ofNat 64 32))).toNat = _
  rw [low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from by decide]
  refine (BitVec.toNat_shiftLeft).trans ?_
  rw [Nat.shiftLeft_eq]
  omega

/-- `jb` after a 32-bit comparison. -/
theorem jb_lit {a : Sym} {e c : Nat} (h : (a.eval env).toNat = e) (he : e < 2 ^ 32) (hc : c < 2 ^ 32) : (SBool.cmp .ult .W32 a (.lit c)).eval env = decide (e < c) := by
  have := jae_lit h he hc
  rw [Bool.eq_iff_iff] at this ⊢
  change (!(SBool.cmp .ult .W32 a (.lit c)).eval env) = true ↔ _ at this
  rw [Bool.not_eq_true', decide_eq_true_eq] at this
  rw [decide_eq_true_eq]
  cases h : (SBool.cmp .ult .W32 a (.lit c)).eval env <;> rw [h] at this <;> simp at this ⊢ <;> omega

/-- `jne` after a 64-bit subtraction. -/
theorem jne_sub (a b : Sym) : (SBool.not (.cmp .eq .W64 a b)).eval env = decide (a.eval env ≠ b.eval env) := by
  rw [Bool.eq_iff_iff]
  show (!(low .W64 (a.eval env) == low .W64 (b.eval env))) = true ↔ _
  rw [low_W64, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]

/-- `or $1` is not zero. -/
theorem or_one (a : Sym) : ((Sym.bin .or .W32 a (.lit 1)).eval env).setWidth 32 ≠ 0#32 := by
  intro h
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, or32] at h
  have hb : ((a.eval env).toNat % 2 ^ 32 ||| (Sym.eval env (.lit 1)).toNat % 2 ^ 32).testBit 0 = true := by
    rw [Nat.testBit_or, show (Sym.eval env (.lit 1)).toNat % 2 ^ 32 = 1 from rfl]
    simp
  have := congrArg (fun x : Nat ↦ x.testBit 0) h
  simp only [Nat.testBit_mod_two_pow] at this
  rw [hb] at this
  simp at this

omit [Kraken.Labels] in
/-- Two numbers side by side. -/
theorem or_add {a b c x : Nat} (ha : a = 2 ^ c * x) (hb : b < 2 ^ c) : a ||| b = 2 ^ c * x + b := by
  rw [ha, Nat.two_pow_add_eq_or_of_lt hb]

omit [Kraken.Labels] in
/-- The page test: it is false only when neither string's offset in its page is above 4064. -/
theorem page_test {v : BitVec 64} (hv : v.toNat < 4096)
    (h : ((!(low .W32 v == low .W32 4064#64)) && ((low .W32 (ext .W32 (low .W32 v - low .W32 4064#64))).msb == ((low .W32 v - low .W32 4064#64).signed != (low .W32 v).signed - (low .W32 4064#64).signed))) = false) :
    v.toNat ≤ 4064 := by
  refine Nat.le_of_not_lt fun hlt ↦ ?_
  have all : ∀ i < 31, ((!(low .W32 (BitVec.ofNat 64 (4065 + i)) == low .W32 4064#64)) && ((low .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 (4065 + i)) - low .W32 4064#64))).msb ==
      ((low .W32 (BitVec.ofNat 64 (4065 + i)) - low .W32 4064#64).signed != (low .W32 (BitVec.ofNat 64 (4065 + i))).signed - (low .W32 4064#64).signed))) = true := by decide +kernel
  have := all (v.toNat - 4065) (by omega)
  rw [show BitVec.ofNat 64 (4065 + (v.toNat - 4065)) = v by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega, h] at this
  cases this

/-- `bswap` and `shr $1` of a number of 16 bits: a multiple of `2^15`, from which the number follows. -/
theorem half {q : Reg64} (hq : (env.regs q).toNat < 2 ^ 16) :
    ∃ y, ((Sym.bin .shr .W32 (.un .bswap .W32 (.reg q)) (.lit 1)).eval env).toNat = 2 ^ 15 * y ∧ y < 2 ^ 16 ∧ (bswap32 (low .W32 (env.regs q))).toNat = 2 ^ 16 * y := by
  generalize hb : bswap32 (low .W32 (env.regs q)) = b
  have h0 : b.toNat % 2 ^ 16 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 16
    · have : b.toNat.testBit i = b.getLsbD i := rfl
      rw [this, ← hb]
      have e : (bswap32 (low .W32 (env.regs q))).getLsbD i = (low .W32 (env.regs q)).getLsbD (8 * (3 - i / 8) + i % 8) := swap32_bit _ (by omega)
      rw [e]
      have : (low .W32 (env.regs q)).toNat.testBit (8 * (3 - i / 8) + i % 8) = false := by
        rw [lo32]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show _ < 2 ^ 16 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [show (low .W32 (env.regs q)).getLsbD (8 * (3 - i / 8) + i % 8) = false from this]
      simp
    · simp [hi]
  have hlt := b.isLt
  refine ⟨b.toNat / 2 ^ 16, ?_, by simp only [Width.bits] at hlt; omega, by omega⟩
  show (ext .W32 ((low .W32 (ext .W32 (bswap32 (low .W32 (env.regs q))))).ushiftRight (shiftCount .W32 (BitVec.ofNat 64 1)))).toNat = _
  rw [hb, ex32, show shiftCount .W32 (BitVec.ofNat 64 1) = 1 from by decide]
  refine (BitVec.toNat_ushiftRight ..).trans ?_
  rw [lo32, ex32, Nat.shiftRight_eq_div_pow]
  simp only [Width.bits] at hlt
  omega

/-- EAX after a 32-bit difference. -/
theorem sub_zero32 (a b : Sym) : ((Sym.bin .sub .W32 a b).eval env).setWidth 32 = 0#32 ↔ (a.eval env).toNat % 2 ^ 32 = (b.eval env).toNat % 2 ^ 32 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, sub32]
  show _ % 2 ^ 32 % 2 ^ 32 = 0 ↔ _
  omega

end

variable [Host] {k : Nat} {m : MachineData} {V : VVs} {st : MachineState}

/-- **The test of 16 bytes**: `vpmovmskb`, `sub $0xffff`, `jne`. -/
theorem test16 (hp : Placed code k) {ρ ρ' : Roles} {i jd js : Nat} {R : MachineState → Prop} (h : CAt (F m) m k i ρ V st) (hd : code[i]? = some (mskb .rax (.xmm .mm2))) {P : Nat → Prop}
    (hv : V .mm2 = some (16, .eqs P)) (hρ : ρ.filter (fun p : Reg64 × Val ↦ List.all [.rax] fun x ↦ decide (p.1 ≠ x)) = ρ') {cuts : List Nat} {S : SState}
    (hrun : run code jt cuts (i + 1) gprInit = some [⟨[(.not (.cmp .eq .W32 (.reg .rax) (.lit 65535)), true)], S, .at jd⟩, ⟨[(.not (.cmp .eq .W32 (.reg .rax) (.lit 65535)), false)], S, .at js⟩])
    (hS : (keepsC S && S.reg .rax == some (.bin .sub .W32 (.reg .rax) (.lit 65535))) = true) (hk : keepsρ S ρ' = true)
    (hdiff : ∀ st', CAt (F m) m k jd ρ' V st' → Miss P 16 (st'.data.regs.get64 .rax) → Eventually (step1 Host.exe) R st')
    (hsame : ∀ st', CAt (F m) m k js ((.rax, .num 0) :: ρ') V st' → (∀ t < 16, P t) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  rw [Bool.and_eq_true, beq_iff_eq] at hS
  refine h.test (w := .W128) hp hd hv (by decide) (.inr rfl) hρ hrun hS.1 hS.2 (c := 16) (Nat.le_refl _) (f := fun x ↦ (2 ^ 32 - 65535 + x) % 2 ^ 32)
    (fun x hx ↦ ⟨Nat.mod_lt _ (by decide), by change x < 2 ^ 16 at hx; omega⟩) (fun d _ hx ↦ ?_) (fun d g hr hg ↦ kept hr hk hg) hdiff
    fun st' h' hP ⟨x, hx, h0, h1⟩ ↦ hsame st' (h'.add (num_of (n := 0) (h1.trans (by change x < 2 ^ 16 at hx; omega)))) hP
  change (d.regs.get64 .rax).toNat < 2 ^ 16 at hx
  constructor
  · show (!(low .W32 (d.regs.get64 .rax) == low .W32 65535#64)) = true ↔ _
    rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, lo32, lo32, show (65535#64).toNat = 65535 from rfl]
    omega
  · rw [sub32]
    show (2 ^ 32 - 65535 + (d.regs.get64 .rax).toNat % 2 ^ 32) % 2 ^ 32 = _
    omega

/-- A return after a difference. -/
theorem differ (hp : Placed code k) (he : Entry m) {ρ : Roles} (h : CAt (F m) m k 244 ρ V st) (hr : (st.data.regs.get64 .rax).setWidth 32 ≠ 0#32)
    (hall : ¬ ∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j) : Eventually (step1 Host.exe) (Post m) st :=
  h.ret hp (.inr rfl) rfl he.stk rfl ⟨fun h ↦ (hr h).elim, fun h ↦ (hall h).elim⟩

/-- 2 to 31 bytes with 32 in the page. -/
theorem one_load (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 205 (ρ0 m) V st) (h1 : 2 ≤ (F m).n) (h2 : (F m).n < 32) (hD : (reg m .rdi).toNat % 4096 ≤ 4064)
    (hS : (reg m .rsi).toNat % 4096 ≤ 4064) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨p1, p2⟩ := he.page h1 h2 hD hS
  have l1 := (reg m .rdi).isLt
  have l2 := (reg m .rsi).isLt
  have hok : ({ F m with n := 32 } : Frame).Ok := ⟨p1, p2, by show (reg m .rdi).toNat + 32 ≤ _; omega, by show (reg m .rsi).toNat + 32 ≤ _; omega⟩
  refine (h.len 32).ops hok hp (ds := (code.drop 205).take 2) (ops := [.load .W256 .mm2 ⟨.rsi, none, 0⟩, .cmp .W256 .mm2 ⟨.rdi, none, 0⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  have h1' := h1'.len (F m).n
  refine CAt.test (F := F m) (w := .W256) (r := .ymm .mm2) (q := .rax) h1' hp rfl (by rfl) (Nat.le_refl _) (.inr rfl) rfl w208 (by decide) (by rfl) (c := (F m).n) (Nat.le_of_lt h2) (f := fun x ↦ (x + 1) % 2 ^ 32)
    (ρ1 := ρa 0) (fun x _ ↦ ⟨Nat.mod_lt _ (by decide), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt h2))⟩) (fun d hr _ ↦ ?_) (fun d g hr hg ↦ ⟨kreg hg rfl hr.1, kreg hg rfl hr.2.1, trivial⟩)
    (fun st' h' hm ↦ ?_) fun st' h' hP _ ↦ ?_
  · have e := (inc_ok (q := .rax) (d := d)).2
    have hn : (Sym.eval (Env.ofMachine d []) (.reg .rdx)).toNat = (F m).n := of_num hr.2.2.1 (by omega)
    refine ⟨?_, e⟩
    rw [jne32, bzhi32 _ _ hn (Nat.le_of_lt h2), e, decide_eq_true_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt h2))]
    have := Nat.mod_lt ((d.regs.get64 .rax).toNat + 1) (Nat.two_pow_pos (F m).n)
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (Nat.le_of_lt h2)
    rw [Nat.mod_eq_of_lt (a := _ % 2 ^ (F m).n) (by omega)]
  · exact exit0 hp he h' (Int.le_refl 0) (fun t ht ↦ .inl (by omega)) (fun t _ h ↦ same_of h (by off)) hm
  · refine h'.one (ρ' := []) hp w211 (by decide) (fun _ _ ↦ trivial) fun st2 h2' g2 ↦ done hp he h2' (g2 .rax (.lit 0) rfl) (.inl rfl) rfl fun j j0 j1 ↦ span hP (b := 0) (by off) j j0 (by omega)

/-- 16 to 31 bytes. -/
theorem small16 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 260 (ρ0 m) V st) (h1 : 16 ≤ (F m).n) (h2 : (F m).n < 32) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.ops he.ok hp (ds := (code.drop 260).take 2) (ops := [.load .W128 .mm2 ⟨.rsi, none, 0⟩, .cmp .W128 .mm2 ⟨.rdi, none, 0⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine test16 hp h1' rfl (by rfl) rfl w263 (by decide) rfl (fun st1 h' hm ↦ ?_) fun st2 h2' e ↦ ?_
  · exact exit0 hp he (h'.conv ⟨h'.roles.1, h'.roles.2.1, trivial⟩) (Int.le_refl 0) (fun t ht ↦ .inl (by omega)) (fun t _ h ↦ same_of h (by off)) hm
  have s1 := span e (b := 0) (by off)
  refine h2'.ops he.ok hp (ds := (code.drop 265).take 1) (ops := [.load .W128 .mm2 ⟨.rsi, some .rdx, 18446744073709551600⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine h1'.one (ρ' := ρa ((F m).n - 16)) hp w266 (by decide) (fun g hg ↦ ⟨?_, ?_, trivial⟩) fun st2 h2' _ ↦ ?_
  · dsimp only
    rw [hg _ _ rfl]
    role [h1'.roles.2.1, h1'.roles.2.2.2.1]
  · dsimp only
    rw [hg _ _ rfl]
    role [h1'.roles.2.2.1, h1'.roles.2.2.2.1]
  refine h2'.ops he.ok hp (ds := (code.drop 268).take 1) (ops := [.cmp .W128 .mm2 ⟨.rdi, none, 0⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine test16 hp h1' rfl (by rfl) rfl w270 (by decide) rfl (fun st1 h' hm ↦ ?_) fun st2 h2' e ↦ ?_
  · exact exit0 hp he h' (by omega) (fun t ht ↦ .inl (by omega)) (fun t _ h ↦ same_of h (by off)) hm
  · refine done hp he h2' h2'.roles.1 (.inr rfl) rfl fun j j0 j1 ↦ ?_
    by_cases hj : j < 16
    · exact s1 j j0 hj
    · exact span e (b := (F m).n - 16) (by off) j (by omega) (by omega)

omit [Host] in
/-- Two loads that cover the strings. -/
theorem cover {w : Nat} (h1 : w ≤ (F m).n) (h2 : (F m).n ≤ 2 * w) : (∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j) ↔ (∀ i < w, (F m).same (0 + (i : Nat))) ∧ (∀ i < w, (F m).same ((F m).n - w + (i : Nat))) := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ h _ (by omega) (by omega), fun i hi ↦ h _ (by omega) (by omega)⟩
  · rintro ⟨a, b⟩ j j0 j1
    by_cases hj : j < w
    · exact span a rfl j j0 (by omega)
    · exact span b rfl j (by omega) (by omega)

omit [Host] in
/-- The address of the last bytes. -/
theorem last_adr (c : BitVec 64) (o : Int) (ho : (F m).n + c.toInt = o) {ρ : Roles} (h3 : ρ.lookup .rdx = some (.num (F m).n)) :
    (ρ.lookup .rdi = some (.dst 0) → Adr.val ρ ⟨.rdi, some .rdx, c⟩ = some (.dst o)) ∧ (ρ.lookup .rsi = some (.src 0) → Adr.val ρ ⟨.rsi, some .rdx, c⟩ = some (.src o)) := by
  subst ho
  constructor
  all_goals
    intro h
    unfold Adr.val
    dsimp only
    rw [h, h3]
    simp only [Val.add, Int.zero_add]

/-- 8 to 15 bytes. -/
theorem small8 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 250 (ρ0 m) V st) (h1 : 8 ≤ (F m).n) (h2 : (F m).n < 16) : Eventually (step1 Host.exe) (Post m) st := by
  have b1 : (0 : Int) + ((Width.bytes .W64 : Nat) : Int) ≤ (F m).n := by show 0 + ((8 : Nat) : Int) ≤ _; omega
  have b2 : ((F m).n : Int) - 8 + ((Width.bytes .W64 : Nat) : Int) ≤ (F m).n := by show _ + ((8 : Nat) : Int) ≤ _; omega
  have hc := cover (m := m) (w := 8) h1 (by omega)
  have q1 := num_same he.ok (be := true) (fun _ ↦ .inr rfl) (Int.le_refl 0) b1
  have q2 := num_same he.ok (be := true) (fun _ ↦ .inr rfl) (by omega) b2
  refine h.lload hp he.ok (r := .rax) (w := .W64) (be := true) (by rfl) (by rfl) (.inr rfl) (Int.le_refl 0) b1 (.inr rfl) rfl fun st1 h1' _ v1 ↦ ?_
  refine h1'.lload hp he.ok (r := .rcx) (w := .W64) (be := true) (by rfl) (by rfl) (.inl rfl) (Int.le_refl 0) b1 (.inl rfl) rfl fun st2 h2' g2 v2 ↦ ?_
  have v1 := (g2 _ (by decide)).trans v1
  refine h2'.branch2 hp w252 (by decide) (fun S hS g hg ↦ kept h2'.roles (by rcases hS with rfl | rfl <;> rfl) hg) (fun hb st3 h3 g3 ↦ ?_) fun hb st3 h3 g3 ↦ ?_
  all_goals rw [jne_sub] at hb
  · have hb : st2.data.regs.get64 .rax ≠ st2.data.regs.get64 .rcx := of_decide_eq_true hb
    refine differ hp he h3 (by rw [g3 _ _ rfl]; exact or_one _) fun h ↦ hb ?_
    rw [v1, v2]
    exact q1.mpr (hc.mp h).1
  have hb : st2.data.regs.get64 .rax = st2.data.regs.get64 .rcx := Classical.not_not.mp (of_decide_eq_false hb)
  rw [v1, v2] at hb
  have s1 := q1.mp hb
  refine h3.lload hp he.ok (r := .rax) (w := .W64) (be := true) (by rfl) ((last_adr _ _ (by rfl) rfl).1 rfl) (.inr rfl) (o := (F m).n - 8) (by omega) b2 (.inr rfl) rfl fun st1 h1' _ v1 ↦ ?_
  refine h1'.lload hp he.ok (r := .rcx) (w := .W64) (be := true) (by rfl) ((last_adr _ _ (by rfl) rfl).2 rfl) (.inl rfl) (o := (F m).n - 8) (by omega) b2 (.inl rfl) rfl fun st2 h2' g2 v2 ↦ ?_
  have v1 := (g2 _ (by decide)).trans v1
  refine h2'.branch2 hp w256 (by decide) (fun S hS g hg ↦ kept h2'.roles (by rcases hS with rfl | rfl <;> rfl) hg) (fun hb st3 h3 g3 ↦ ?_) fun hb st3 h3 g3 ↦ ?_
  all_goals rw [jne_sub] at hb
  · have hb : st2.data.regs.get64 .rax ≠ st2.data.regs.get64 .rcx := of_decide_eq_true hb
    refine differ hp he h3 (by rw [g3 _ _ rfl]; exact or_one _) fun h ↦ hb ?_
    rw [v1, v2]
    exact q2.mpr (hc.mp h).2
  · have hb : st2.data.regs.get64 .rax = st2.data.regs.get64 .rcx := Classical.not_not.mp (of_decide_eq_false hb)
    refine done hp he h3 ?_ (.inr rfl) rfl (hc.mpr ⟨s1, q2.mp (by rw [← v1, ← v2]; exact hb)⟩)
    rw [g3 _ _ rfl, ev_sub]
    show st2.data.regs.get64 .rax - st2.data.regs.get64 .rcx = _
    rw [hb, BitVec.sub_self]

/-- 4 to 7 bytes. -/
theorem small4 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 222 (ρ0 m) V st) (h1 : 4 ≤ (F m).n) (h2 : (F m).n < 8) : Eventually (step1 Host.exe) (Post m) st := by
  have b1 : (0 : Int) + ((Width.bytes .W32 : Nat) : Int) ≤ (F m).n := by show 0 + ((4 : Nat) : Int) ≤ _; omega
  have b2 : ((F m).n : Int) - 4 + ((Width.bytes .W32 : Nat) : Int) ≤ (F m).n := by show _ + ((4 : Nat) : Int) ≤ _; omega
  have hc := cover (m := m) (w := 4) h1 (by omega)
  have q1 := num_same he.ok (be := true) (fun _ ↦ .inl rfl) (Int.le_refl 0) b1
  have q2 := num_same he.ok (be := true) (fun _ ↦ .inl rfl) (by omega) b2
  refine h.lload hp he.ok (r := .rax) (w := .W32) (be := true) (by rfl) (by rfl) (.inr rfl) (Int.le_refl 0) b1 (.inr rfl) rfl fun st1 h1' _ v1 ↦ ?_
  refine h1'.lload hp he.ok (r := .rcx) (w := .W32) (be := true) (by rfl) (by rfl) (.inl rfl) (Int.le_refl 0) b1 (.inl rfl) rfl fun st2 h2' g2 v2 ↦ ?_
  have v1 := (g2 _ (by decide)).trans v1
  refine h2'.one hp w224 (by decide) (fun g hg ↦ kept h2'.roles rfl hg) fun st3 h3 g3 ↦ ?_
  have u1 := (congrArg BitVec.toNat (g3 .rax _ rfl)).trans (shl64 _ (by show (st2.data.regs.get64 .rax).toNat < _; rw [v1]; exact num_lt))
  have u2 := (congrArg BitVec.toNat (g3 .rcx _ rfl)).trans (shl64 _ (by show (st2.data.regs.get64 .rcx).toNat < _; rw [v2]; exact num_lt))
  change _ = 2 ^ 32 * (st2.data.regs.get64 .rax).toNat at u1
  change _ = 2 ^ 32 * (st2.data.regs.get64 .rcx).toNat at u2
  rw [v1] at u1
  rw [v2] at u2
  refine h3.lload hp he.ok (r := .rdi) (w := .W32) (be := true) (by rfl) ((last_adr _ _ (by rfl) rfl).1 rfl) (.inr rfl) (o := (F m).n - 4) (by omega) b2 (.inl rfl) rfl fun st4 h4 g4 v4 ↦ ?_
  refine h4.lload hp he.ok (r := .rsi) (w := .W32) (be := true) (by rfl) ((last_adr _ _ (by rfl) rfl).2 rfl) (.inl rfl) (o := (F m).n - 4) (by omega) b2 (.inl rfl) rfl fun st5 h5 g5 v5 ↦ ?_
  have v4 := (g5 _ (by decide)).trans v4
  rw [← g4 _ (by decide), ← g5 _ (by decide)] at u1 u2
  have l1 := num_lt (F := F m) (p := (Val.dst ((F m).n - 4)).val (F m)) (w := .W32) (be := true)
  have l2 := num_lt (F := F m) (p := (Val.src ((F m).n - 4)).val (F m)) (w := .W32) (be := true)
  have x1 : (Sym.eval (Env.ofMachine st5.data []) (.bin .or .W64 (.reg .rax) (.reg .rdi))).toNat = _ := (or64 _ _).trans (or_add u1 (by show (st5.data.regs.get64 .rdi).toNat < _; rw [v4]; exact l1))
  have x2 : (Sym.eval (Env.ofMachine st5.data []) (.bin .or .W64 (.reg .rcx) (.reg .rsi))).toNat = _ := (or64 _ _).trans (or_add u2 (by show (st5.data.regs.get64 .rsi).toNat < _; rw [v5]; exact l2))
  change _ = _ + (st5.data.regs.get64 .rdi).toNat at x1
  change _ = _ + (st5.data.regs.get64 .rsi).toNat at x2
  rw [v4] at x1
  rw [v5] at x2
  have key : Sym.eval (Env.ofMachine st5.data []) (.bin .or .W64 (.reg .rax) (.reg .rdi)) = Sym.eval (Env.ofMachine st5.data []) (.bin .or .W64 (.reg .rcx) (.reg .rsi)) ↔
      ∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j := by
    rw [hc, ← BitVec.toNat_inj, x1, x2]
    refine Iff.trans ?_ (and_congr q1 q2)
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj]
    simp only [Width.bits] at l1 l2
    omega
  refine h5.branch2 (ρ' := []) hp w228 (by decide) (fun _ _ _ _ ↦ trivial) (fun hb st3 h3 g3 ↦ ?_) fun hb st3 h3 g3 ↦ ?_
  all_goals rw [jne_sub] at hb
  · exact differ hp he h3 (by rw [g3 _ _ rfl]; exact or_one _) fun h ↦ of_decide_eq_true hb (key.mpr h)
  · have hb := Classical.not_not.mp (of_decide_eq_false hb)
    refine done hp he h3 ?_ (.inr rfl) rfl (key.mp hb)
    rw [g3 _ _ rfl, ev_sub, hb, BitVec.sub_self]

/-- 2 and 3 bytes. -/
theorem small2 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 275 (ρ0 m) V st) (h1 : 2 ≤ (F m).n) (h2 : (F m).n < 4) : Eventually (step1 Host.exe) (Post m) st := by
  have b1 : (0 : Int) + ((Width.bytes .W16 : Nat) : Int) ≤ (F m).n := by show 0 + ((2 : Nat) : Int) ≤ _; omega
  have b2 : ((F m).n : Int) - 1 + ((Width.bytes .W8 : Nat) : Int) ≤ (F m).n := by show _ + ((1 : Nat) : Int) ≤ _; omega
  have q1 := num_same he.ok (be := false) (by decide) (Int.le_refl 0) b1
  have q2 := num_same he.ok (be := false) (by decide) (by omega) b2
  refine h.lload hp he.ok (r := .rax) (w := .W16) (be := false) (by rfl) (by rfl) (.inr rfl) (Int.le_refl 0) b1 (.inr rfl) rfl fun st1 h1' _ v1 ↦ ?_
  refine h1'.lload hp he.ok (r := .rcx) (w := .W16) (be := false) (by rfl) (by rfl) (.inl rfl) (Int.le_refl 0) b1 (.inl rfl) rfl fun st2 h2' g2 v2 ↦ ?_
  have v1 := (g2 _ (by decide)).trans v1
  have n1 : (st2.data.regs.get64 .rax).toNat < 2 ^ 16 := by rw [v1]; exact num_lt
  have n2 : (st2.data.regs.get64 .rcx).toNat < 2 ^ 16 := by rw [v2]; exact num_lt
  obtain ⟨y1, u1, l1, w1⟩ := half (env := Env.ofMachine st2.data []) (q := .rax) n1
  obtain ⟨y2, u2, l2, w2⟩ := half (env := Env.ofMachine st2.data []) (q := .rcx) n2
  have hy : y1 = y2 ↔ st2.data.regs.get64 .rax = st2.data.regs.get64 .rcx := by
    constructor
    · intro h
      have e : bswap32 (low .W32 (st2.data.regs.get64 .rax)) = bswap32 (low .W32 (st2.data.regs.get64 .rcx)) := BitVec.eq_of_toNat_eq (w1.trans (by rw [h]; exact w2.symm))
      have e : low .W32 (st2.data.regs.get64 .rax) = low .W32 (st2.data.regs.get64 .rcx) := by
        have := congrArg (bswap32 (n := 32)) e
        exact (swap32 _).symm.trans (this.trans (swap32 _))
      have e := congrArg BitVec.toNat e
      rw [lo32, lo32] at e
      exact BitVec.eq_of_toNat_eq (by omega)
    · intro h
      change (bswap32 (low .W32 (st2.data.regs.get64 .rax))).toNat = _ at w1
      change (bswap32 (low .W32 (st2.data.regs.get64 .rcx))).toNat = _ at w2
      rw [h, w2] at w1
      omega
  rw [v1, v2] at hy
  refine h2'.one hp w277 (by decide) (fun g hg ↦ kept h2'.roles rfl hg) fun st3 h3 g3 ↦ ?_
  have u1 := (congrArg BitVec.toNat (g3 .rax _ rfl)).trans u1
  have u2 := (congrArg BitVec.toNat (g3 .rcx _ rfl)).trans u2
  refine h3.lload hp he.ok (r := .rdi) (w := .W8) (be := false) (by rfl) ((last_adr _ _ (by rfl) rfl).1 rfl) (.inr rfl) (o := (F m).n - 1) (by omega) b2 (.inl rfl) rfl fun st4 h4 g4 v4 ↦ ?_
  refine h4.lload hp he.ok (r := .rsi) (w := .W8) (be := false) (by rfl) ((last_adr _ _ (by rfl) rfl).2 rfl) (.inl rfl) (o := (F m).n - 1) (by omega) b2 (.inl rfl) rfl fun st5 h5 g5 v5 ↦ ?_
  have v4 := (g5 _ (by decide)).trans v4
  rw [← g4 _ (by decide), ← g5 _ (by decide)] at u1 u2
  have k1 : (st5.data.regs.get64 .rdi).toNat < 2 ^ 8 := by rw [v4]; exact num_lt
  have k2 : (st5.data.regs.get64 .rsi).toNat < 2 ^ 8 := by rw [v5]; exact num_lt
  have x1 : (Sym.eval (Env.ofMachine st5.data []) (.bin .or .W32 (.reg .rax) (.reg .rdi))).toNat = 2 ^ 15 * y1 + (st5.data.regs.get64 .rdi).toNat := by
    rw [or32]
    show (st5.data.regs.get64 .rax).toNat % 2 ^ 32 ||| (st5.data.regs.get64 .rdi).toNat % 2 ^ 32 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact or_add u1 (by omega)
  have x2 : (Sym.eval (Env.ofMachine st5.data []) (.bin .or .W32 (.reg .rcx) (.reg .rsi))).toNat = 2 ^ 15 * y2 + (st5.data.regs.get64 .rsi).toNat := by
    rw [or32]
    show (st5.data.regs.get64 .rcx).toNat % 2 ^ 32 ||| (st5.data.regs.get64 .rsi).toNat % 2 ^ 32 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact or_add u2 (by omega)
  refine h5.one (ρ' := []) hp w283 (by decide) (fun _ _ ↦ trivial) fun st6 h6 g6 ↦ h6.ret hp (.inr rfl) rfl he.stk rfl ?_
  rw [g6 _ _ rfl, sub_zero32, x1, x2]
  have hyz : y1 = y2 ∧ (st5.data.regs.get64 .rdi).toNat = (st5.data.regs.get64 .rsi).toNat ↔ ∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j := by
    rw [BitVec.toNat_inj, v4, v5]
    refine (and_congr (hy.trans q1) q2).trans ⟨fun ⟨a, b⟩ j j0 j1 ↦ ?_, fun h ↦ ⟨fun i hi ↦ h _ (by omega) (by change i < 2 at hi; omega), fun i hi ↦ h _ (by omega) (by change i < 1 at hi; omega)⟩⟩
    by_cases hj : j < 2
    · exact span a rfl j j0 (by show j < 0 + ((2 : Nat) : Int); omega)
    · exact span b rfl j (by omega) (by show j < _ + ((1 : Nat) : Int); omega)
  rw [← hyz]
  omega

/-- **Fewer than 32 bytes.** -/
theorem small (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 198 (ρ0 m) V st) (h2 : (F m).n < 32) : Eventually (step1 Host.exe) (Post m) st := by
  have hrdx : ∀ {i V st}, CAt (F m) m k i (ρ0 m) V st → (Sym.eval (Env.ofMachine st.data []) (.reg .rdx)).toNat = (F m).n := fun h ↦ of_num h.roles.2.2.1 (by omega)
  have hle : ((SBool.cmp .ult .W32 (.reg .rdx) (.lit 1)).or (.cmp .eq .W32 (.reg .rdx) (.lit 1))).eval (Env.ofMachine st.data []) = decide ((F m).n ≤ 1) := by
    rw [jbe32, hrdx h, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hlt : (SBool.cmp .ult .W32 (.reg .rdx) (.lit 1)).eval (Env.ofMachine st.data []) = decide ((F m).n < 1) := jb_lit (hrdx h) (by omega) (by decide)
  refine walk0 hp w198 (by decide) ⟨trivial, trivial, trivial, trivial⟩ h.pc ⟨fun st1 h' hq ↦ ?_, fun st1 h' hq ↦ ?_, fun st1 h' hq ↦ ?_, trivial⟩
  · have hn : (F m).n < 1 := of_decide_eq_true (hlt.symm.trans h'.2.1.1)
    have h1 := h.next (ρ' := []) h'.1 hq (by decide) h'.2.2 trivial
    exact h1.one (ρ' := []) hp w246 (by decide) (fun _ _ ↦ trivial) fun st2 h2' g2 ↦ done hp he h2' (g2 .rax (.lit 0) rfl) (.inr rfl) rfl fun j j0 j1 ↦ by omega
  · have hn : ¬ (F m).n < 1 := of_decide_eq_false (hlt.symm.trans h'.2.1.1)
    have hn' : (F m).n ≤ 1 := of_decide_eq_true (hle.symm.trans h'.2.1.2.1)
    have h1 := h.next (ρ' := ρ0 m) h'.1 hq (by decide) h'.2.2 (kept h.roles rfl h'.1.regs)
    refine h1.bytes hp he.ok (j := 0) (Int.le_refl 0) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl) ⟨fun h j j0 j1 ↦ same_of h (by omega), fun h ↦ h 0 (Int.le_refl 0) (by omega)⟩ w238 (by decide)
      (.inr rfl) rfl he.stk rfl
  · have hn : ¬ (F m).n ≤ 1 := of_decide_eq_false (hle.symm.trans h'.2.1.1)
    have h1 := h.next (ρ' := ρ0 m) h'.1 hq (by decide) h'.2.2 (kept h.roles rfl h'.1.regs)
    refine h1.branch hp w200 (by decide) (fun g hg ↦ kept h1.roles rfl hg) (fun hc st3 h3 _ ↦ ?_) fun hc st3 h3 _ ↦ ?_
    · refine h3.branch hp w216 (by decide) (fun g hg ↦ kept h3.roles rfl hg) (fun hc st4 h4 _ ↦ ?_) fun hc st4 h4 _ ↦ ?_
      all_goals rw [jae_lit (hrdx h3) (by omega) (by decide)] at hc
      · exact small16 hp he h4 (of_decide_eq_true hc) h2
      have n16 := of_decide_eq_false hc
      refine h4.branch hp w218 (by decide) (fun g hg ↦ kept h4.roles rfl hg) (fun hc st5 h5 _ ↦ ?_) fun hc st5 h5 _ ↦ ?_
      all_goals rw [jae_lit (hrdx h4) (by omega) (by decide)] at hc
      · exact small8 hp he h5 (of_decide_eq_true hc) (by omega)
      have n8 := of_decide_eq_false hc
      refine h5.branch hp w220 (by decide) (fun g hg ↦ kept h5.roles rfl hg) (fun hc st6 h6 _ ↦ ?_) fun hc st6 h6 _ ↦ ?_
      all_goals rw [jb_lit (hrdx h5) (by omega) (by decide)] at hc
      · exact small2 hp he h6 (by omega) (of_decide_eq_true hc)
      · have n4 := of_decide_eq_false hc
        exact small4 hp he h6 (by omega) (by omega)
    · generalize hv : Sym.eval (Env.ofMachine st1.data []) (.bin .and .W32 (.bin .or .W32 (.un .trunc .W32 (.reg .rdi)) (.reg .rsi)) (.lit 4095)) = v
      have e1 : st1.data.regs.get64 .rdi = reg m .rdi := h1.roles.1.trans (BitVec.add_zero _)
      have e2 : st1.data.regs.get64 .rsi = reg m .rsi := h1.roles.2.1.trans (BitVec.add_zero _)
      have hv' : v.toNat = (reg m .rdi).toNat % 4096 ||| (reg m .rsi).toNat % 4096 := by
        rw [← hv, show (4095 : Nat) = 2 ^ 12 - 1 from rfl, and32 _ 12 (by decide), or32, trunc32]
        show ((st1.data.regs.get64 .rdi).toNat % 2 ^ 32 % 2 ^ 32 ||| (st1.data.regs.get64 .rsi).toNat % 2 ^ 32) % 2 ^ 12 = _
        rw [e1, e2, Nat.or_mod_two_pow]
        congr 1 <;> omega
      have hlt : v.toNat < 4096 := by rw [hv']; exact Nat.or_lt_two_pow (n := 12) (by omega) (by omega)
      have hle := page_test hlt (by rw [← hv]; exact hc)
      rw [hv'] at hle
      have a1 := Nat.left_le_or (n := (reg m .rdi).toNat % 4096) (m := (reg m .rsi).toNat % 4096)
      have a2 := Nat.right_le_or (n := (reg m .rdi).toNat % 4096) (m := (reg m .rsi).toNat % 4096)
      exact one_load hp he h3 (by omega) h2 (by omega) (by omega)

end

end ProverGlibc.Memcmp
