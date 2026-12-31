module

public import ProverGlibc.Memcmp.Exits
public meta import ProverGlibc.Memcmp.Common
public meta import ProverGlibc.Frame
public meta import ProverGlibc.Text.Memcmp
import ProverAsm.Heavy

/-!
# 32 bytes and more

`large`: the first 32 bytes; up to 64 the last 32 (`last32`); up to 128 the second 32 and the last 64; up to 256 the first and the last 128; above, a loop over 128 bytes at a time (`loop`) and what is
left of the last 128 (`rest`).
-/

namespace ProverGlibc.Memcmp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memcmp

/-- What a run of loads and comparisons asks, by linear arithmetic. -/
macro "cg" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (offsets [CGoods, COp.Good, COp.held, cheld, $ls,*] <;> ((repeat' apply And.intro) <;> (intros; omega))))

/-- An equation between offsets. -/
macro "off" : tactic => `(tactic| first | rfl | omega | (simp only [BitVec.reduceToInt, Int.zero_add, Int.add_zero] <;> omega))

public section

sym_walk w6 := run code jt [8, 49] 6 gprInit
sym_walk w8 := run code jt [10, 160] 8 gprInit
sym_walk w13 := run code jt [15, 57] 13 gprInit
sym_walk w15 := run code jt [17, 154] 15 gprInit
sym_walk w20 := run code jt [22, 65] 20 gprInit
sym_walk w25 := run code jt [27, 85] 25 gprInit
sym_walk w27 := run code jt [29, 93] 27 gprInit
sym_walk w31 := run code jt [33] 31 gprInit
sym_walk w43 := run code jt [45, 75] 43 gprInit
sym_walk w73 := run code jt [75] 73 gprInit
sym_walk w93 := run code jt [98] 93 gprInit
sym_walk w110 := run code jt [112, 73] 110 gprInit
sym_walk w112 := run code jt [98, 115] 112 gprInit
sym_walk w115 := run code jt [118, 145] 115 gprInit
sym_walk w119 := run code jt [121, 139] 119 gprInit
sym_walk w132 := run code jt [135, 73] 132 gprInit
sym_walk w141 := run code jt [145, 169] 141 gprInit
sym_walk w148 := run code jt [150, 171] 148 gprInit
sym_walk w157 := run code jt [160, 180] 157 gprInit
sym_walk w169 := run code jt [171] 169 gprInit
sym_walk w163 := run code jt [165, 189] 163 gprInit

variable [Host] {k : Nat} {m : MachineData} {V : VVs} {st : MachineState}

/-- The last 32 bytes, when no byte before them differs. -/
theorem last32 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 160 (ρ0 m) V st) (h1 : 32 ≤ (F m).n) (h2 : (F m).n ≤ 128) (hS : ∀ j : Int, 0 ≤ j → j < (F m).n - 32 → (F m).same j) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine h.ops he.ok hp (ds := (code.drop 160).take 2) (ops := [.load .W256 .mm1 ⟨.rsi, some .rdx, 18446744073709551584⟩, .cmp .W256 .mm1 ⟨.rdi, some .rdx, 18446744073709551584⟩]) rfl rfl ?_ fun st1 h' _ ↦ ?_
  · cg [ρ0]
  refine h'.test32 (q := .rax) (r := .ymm .mm1) hp rfl (by rfl) (.inr rfl) rfl w163 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st1 h' e ↦ ?_
  · exact exit_n32 hp he h' h1 h2 (hm.of fun t _ h ↦ same_of h (by off))
  · refine done hp he h' h'.roles.1 (.inl rfl) rfl fun j j0 j1 ↦ ?_
    by_cases hj : j < (F m).n - 32
    · exact hS j j0 hj
    · exact span e (b := (F m).n - 32) (by off) j (by omega) (by omega)

/-- 129 to 256 bytes: the last 128. -/
theorem last128 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 29 ((.rax, .num 0) :: ρ0 m) V st) (h1 : 128 ≤ (F m).n) (h2 : (F m).n ≤ 256) (hS : ∀ j : Int, 0 ≤ j → j < 128 → (F m).same j) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine h.ops he.ok hp (ds := (code.drop 29).take 2) (ops := [.load .W256 .mm1 ⟨.rsi, some .rdx, 18446744073709551488⟩, .load .W256 .mm2 ⟨.rsi, some .rdx, 18446744073709551520⟩]) rfl rfl ?_ fun st1 h' _ ↦ ?_
  · cg [ρ0]
  refine h'.one (ρ' := [(.rax, .num 0), (.rdi, .dst ((F m).n - 128)), (.rsi, .src ((F m).n - 128))]) hp w31 (by decide) (fun g hg ↦ ⟨kreg hg rfl h'.roles.1, ?_, ?_, trivial⟩) fun st2 h2' _ ↦ ?_
  · dsimp only
    rw [hg _ _ rfl]
    role [h'.roles.2.1, h'.roles.2.2.2.1]
  · dsimp only
    rw [hg _ _ rfl]
    role [h'.roles.2.2.1, h'.roles.2.2.2.1]
  refine h2'.ops he.ok hp (ds := (code.drop 33).take 9) (ops := [.cmp .W256 .mm1 ⟨.rdi, none, 0⟩, .cmp .W256 .mm2 ⟨.rdi, none, 32⟩, .load .W256 .mm3 ⟨.rsi, none, 64⟩, .cmp .W256 .mm3 ⟨.rdi, none, 64⟩,
    .load .W256 .mm4 ⟨.rsi, none, 96⟩, .cmp .W256 .mm4 ⟨.rdi, none, 96⟩, .and .mm5 .mm2 .mm1, .and .mm6 .mm4 .mm3, .and .mm7 .mm6 .mm5]) rfl rfl ?_ fun st3 h3 _ ↦ ?_
  · cg [ρ0]
  refine h3.test32 (q := .rcx) (r := .ymm .mm7) hp rfl (by rfl) (.inl rfl) rfl w43 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st1 h' e ↦ ?_
  · refine exit128 hp he (a := (F m).n - 128) (h'.conv h'.roles.2) (by omega) (by omega) (by rfl) (by rfl) (by rfl) (by off) (by off) (by off) (fun t a b c d ↦ ?_) hm
    exact ⟨⟨same_of d (by off), same_of c (by off)⟩, same_of b (by off), same_of a (by off)⟩
  · refine done hp he h' h'.roles.2.1 (.inl rfl) rfl fun j j0 j1 ↦ ?_
    by_cases c0 : j < 128
    · exact hS j j0 c0
    by_cases c1 : j < (F m).n - 96
    · exact span (fun t ht ↦ (e t ht).2.2) (b := (F m).n - 128) (by off) j (by omega) (by omega)
    by_cases c2 : j < (F m).n - 64
    · exact span (fun t ht ↦ (e t ht).2.1) (b := (F m).n - 96) (by off) j (by omega) (by omega)
    by_cases c3 : j < (F m).n - 32
    · exact span (fun t ht ↦ (e t ht).1.2) (b := (F m).n - 64) (by off) j (by omega) (by omega)
    · exact span (fun t ht ↦ (e t ht).1.1) (b := (F m).n - 32) (by off) j (by omega) (by omega)

/-- The end of the loop: the last 32 bytes. -/
theorem rest32 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 145 [(.rdx, .dst ((F m).n - 128)), (.rsi, .diff 0)] V st) (h1 : 256 < (F m).n) (hS : ∀ j : Int, 0 ≤ j → j < (F m).n - 32 → (F m).same j) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine h.ops he.ok hp (ds := (code.drop 145).take 2) (ops := [.load .W256 .mm4 ⟨.rsi, some .rdx, 96⟩, .cmp .W256 .mm4 ⟨.rdx, none, 96⟩]) rfl rfl ?_ fun st1 h' _ ↦ ?_
  · cg [ρ0]
  refine h'.test32 (q := .rax) (r := .ymm .mm4) hp rfl (by rfl) (.inr rfl) rfl w148 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st1 h' e ↦ ?_
  · exact exit_end hp he h' (by omega) (by omega) (hm.of fun t _ h ↦ same_of h (by off))
  · refine done hp he h' h'.roles.1 (.inl rfl) rfl fun j j0 j1 ↦ ?_
    by_cases hj : j < (F m).n - 32
    · exact hS j j0 hj
    · exact span e (b := (F m).n - 32) (by off) j (by omega) (by omega)

omit [Host] in
/-- The last 128 bytes against four masks: from the offsets that they cover. -/
theorem all4 {n : Int} {a b c d : Int} (e : ∀ t < 32, (((F m).same (d + (t : Nat)) ∧ (F m).same (c + (t : Nat))) ∧ ((F m).same (b + (t : Nat)) ∧ (F m).same (a + (t : Nat))))) (ha : a = n) (hb : b = n + 32)
    (hc : c = n + 64) (hd : d = n + 96) : ∀ j, n ≤ j → j < n + 128 → (F m).same j := fun j h1 h2 ↦ by
  by_cases c1 : j < n + 32
  · exact span (fun t ht ↦ (e t ht).2.2) ha j (by omega) (by omega)
  by_cases c2 : j < n + 64
  · exact span (fun t ht ↦ (e t ht).2.1) hb j (by omega) (by omega)
  by_cases c3 : j < n + 96
  · exact span (fun t ht ↦ (e t ht).1.2) hc j (by omega) (by omega)
  · exact span (fun t ht ↦ (e t ht).1.1) hd j (by omega) (by omega)

/-- A difference in 128 bytes above 256, with the second string's distance in RSI. -/
theorem exit_loop (hp : Placed code k) (he : Entry m) {a : Int} (h : CAt (F m) m k 73 [(.rdi, .dst a), (.rsi, .diff 0)] V st) (h0 : 0 ≤ a) (hn : a + 128 ≤ (F m).n)
    {a1 a2 a3 a4 : Int} (h1 : V .mm1 = some (32, .eqs fun t : Nat ↦ (F m).same (a1 + t))) (h2 : V .mm2 = some (32, .eqs fun t : Nat ↦ (F m).same (a2 + t))) (h3 : V .mm3 = some (32, .eqs fun t : Nat ↦ (F m).same (a3 + t)))
    (e1 : a1 = a) (e2 : a2 = a + 32) (e3 : a3 = a + 64) (e4 : a4 = a + 96)
    (hm : Miss (fun t : Nat ↦ ((F m).same (a4 + t) ∧ (F m).same (a3 + t)) ∧ ((F m).same (a2 + t) ∧ (F m).same (a1 + t))) 32 (st.data.regs.get64 .rcx)) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.one (ρ' := ρa a) hp w73 (by decide) (fun g hg ↦ ⟨kreg hg rfl h.roles.1, ?_, trivial⟩) fun st1 h' g1 ↦ ?_
  · dsimp only
    rw [hg _ _ rfl]
    role [h.roles.1, h.roles.2.1]
  · refine exit128 hp he h' h0 hn h1 h2 h3 e1 e2 e3 (fun t a b c d ↦ ?_) (by rw [kreg g1 (r := .rcx) rfl rfl]; exact hm)
    exact ⟨⟨same_of d (by off), same_of c (by off)⟩, same_of b (by off), same_of a (by off)⟩

omit [Host] in
/-- `jae` after a 32-bit comparison. -/
theorem jae_lit [Kraken.Labels] {env : Env} {a : Sym} {e c : Nat} (h : (a.eval env).toNat = e) (he : e < 2 ^ 32) (hc : c < 2 ^ 32) : (SBool.not (.cmp .ult .W32 a (.lit c))).eval env = decide (c ≤ e) := by
  rw [Bool.eq_iff_iff]
  show (!decide ((low .W32 (a.eval env)).toNat < (low .W32 (BitVec.ofNat 64 c)).toNat)) = true ↔ _
  rw [lo32, lo32, h, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- What is left after the loop: the last `128 - x` bytes. -/
theorem rest (hp : Placed code k) (he : Entry m) {x : Nat} (h : CAt (F m) m k 118 [(.rdi, .num x), (.rdx, .dst ((F m).n - 128)), (.rsi, .diff 0), (.rax, .num 0)] V st) (h1 : 256 < (F m).n) (hx : x < 128)
    (hS : ∀ j : Int, 0 ≤ j → j < (F m).n - 128 + x → (F m).same j) : Eventually (step1 Host.exe) (Post m) st := by
  refine h.ops he.ok hp (ds := (code.drop 118).take 1) (ops := [.load .W256 .mm3 ⟨.rsi, some .rdx, 64⟩]) rfl rfl ?_ fun st1 h' _ ↦ ?_
  · cg [ρ0]
  have hrdi : (st1.data.regs.get64 .rdi).toNat = x := of_num h'.roles.1 (by omega)
  refine h'.branch hp w119 (by decide) (fun g hg ↦ kept h'.roles rfl hg) (fun hc st2 h2 _ ↦ ?_) (fun hc st2 h2 _ ↦ ?_)
  · rw [jae_lit (env := Env.ofMachine st1.data []) (a := .reg .rdi) (e := x) hrdi (by omega) (by decide), decide_eq_true_eq] at hc
    refine h2.ops he.ok hp (ds := (code.drop 139).take 1) (ops := [.cmp .W256 .mm3 ⟨.rdx, none, 64⟩]) rfl rfl ?_ fun st3 h3 _ ↦ ?_
    · cg [ρ0]
    refine h3.test32 (q := .rax) (r := .ymm .mm3) hp rfl (by rfl) (.inr rfl) rfl w141 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st1 h' e ↦ ?_
    · refine h'.one (ρ' := [(.rdx, .dst ((F m).n - 160)), (.rsi, .diff 0)]) hp w169 (by decide) (fun g hg ↦ ⟨?_, kreg hg rfl h'.roles.2.2.1, trivial⟩) fun st4 h4 g4 ↦ ?_
      · dsimp only
        rw [hg _ _ rfl]
        role [h'.roles.2.1]
      · exact exit_end hp he h4 (by omega) (by omega) (by rw [kreg g4 (r := .rax) rfl rfl]; exact hm.of fun t _ h ↦ same_of h (by off))
    · refine rest32 hp he (h'.conv ⟨h'.roles.2.2.1, h'.roles.2.2.2.1, trivial⟩) h1 fun j j0 j1 ↦ ?_
      by_cases hj : j < (F m).n - 64
      · exact hS j j0 (by omega)
      · exact span e (b := (F m).n - 64) (by off) j (by omega) (by omega)
  · refine h2.ops he.ok hp (ds := (code.drop 121).take 10) (ops := [.load .W256 .mm1 ⟨.rsi, some .rdx, 0⟩, .cmp .W256 .mm1 ⟨.rdx, none, 0⟩, .load .W256 .mm2 ⟨.rsi, some .rdx, 32⟩, .cmp .W256 .mm2 ⟨.rdx, none, 32⟩,
      .cmp .W256 .mm3 ⟨.rdx, none, 64⟩, .load .W256 .mm4 ⟨.rsi, some .rdx, 96⟩, .cmp .W256 .mm4 ⟨.rdx, none, 96⟩, .and .mm5 .mm2 .mm1, .and .mm6 .mm4 .mm3, .and .mm7 .mm6 .mm5]) rfl rfl ?_ fun st3 h3 _ ↦ ?_
    · cg [ρ0]
    refine h3.test32 (q := .rcx) (r := .ymm .mm7) (ρ1 := [(.rdi, .dst ((F m).n - 128)), (.rsi, .diff 0), (.rax, .num 0)]) hp rfl (by rfl) (.inl rfl) rfl w132 (by decide)
      (fun d g hr hg ↦ ⟨(hg .rdi (.reg .rdx) rfl).trans hr.2.1, kreg hg rfl hr.2.2.1, kreg hg rfl hr.2.2.2.1, trivial⟩) (fun st1 h' hm ↦ ?_) fun st1 h' e ↦ ?_
    · exact exit_loop hp he (h'.conv ⟨h'.roles.1, h'.roles.2.1, trivial⟩) (by omega) (by omega) (by rfl) (by rfl) (by rfl) (by off) (by off) (by off) (by off) hm
    · refine done hp he h' h'.roles.2.2.2.1 (.inl rfl) rfl fun j j0 j1 ↦ ?_
      by_cases hj : j < (F m).n - 128
      · exact hS j j0 (by omega)
      · exact all4 e (n := (F m).n - 128) (by off) (by off) (by off) (by off) j (by omega) (by omega)

/-- **The loop**: `p` bytes are the same, and at least 128 are left. -/
theorem loop (hp : Placed code k) (he : Entry m) (h256 : 256 < (F m).n) : ∀ (N : Nat) {p : Int} {V : VVs} {st : MachineState}, (F m).n - p ≤ N → 0 ≤ p → p + 128 < (F m).n →
    CAt (F m) m k 98 [(.rdi, .dst p), (.rdx, .dst ((F m).n - 128)), (.rsi, .diff 0), (.rax, .num 0)] V st → (∀ j : Int, 0 ≤ j → j < p → (F m).same j) → Eventually (step1 Host.exe) (Post m) st
  | 0, p, V, st, hN, h0, h1, h, hS => by omega
  | N + 1, p, V, st, hN, h0, h1, h, hS => by
    have hD := he.ok.wrapD
    refine h.ops he.ok hp (ds := (code.drop 98).take 11) (ops := [.load .W256 .mm1 ⟨.rsi, some .rdi, 0⟩, .cmp .W256 .mm1 ⟨.rdi, none, 0⟩, .load .W256 .mm2 ⟨.rsi, some .rdi, 32⟩, .cmp .W256 .mm2 ⟨.rdi, none, 32⟩,
      .load .W256 .mm3 ⟨.rsi, some .rdi, 64⟩, .cmp .W256 .mm3 ⟨.rdi, none, 64⟩, .load .W256 .mm4 ⟨.rsi, some .rdi, 96⟩, .cmp .W256 .mm4 ⟨.rdi, none, 96⟩, .and .mm5 .mm2 .mm1, .and .mm6 .mm4 .mm3,
      .and .mm7 .mm6 .mm5]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
    · cg [ρ0]
    refine h1'.test32 (q := .rcx) (r := .ymm .mm7) hp rfl (by rfl) (.inl rfl) rfl w110 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st2 h2 e ↦ ?_
    · exact exit_loop hp he (h'.conv ⟨h'.roles.1, h'.roles.2.2.1, trivial⟩) h0 (by omega) (by rfl) (by rfl) (by rfl) (by off) (by off) (by off) (by off) hm
    have hS' : ∀ j : Int, 0 ≤ j → j < p + 128 → (F m).same j := fun j j0 j1 ↦ by
      by_cases hj : j < p
      · exact hS j j0 hj
      · exact all4 e (n := p) (by off) (by off) (by off) (by off) j (by omega) (by omega)
    have hrdi : (Sym.bin .sub .W64 (.reg .rdi) (.lit 18446744073709551488)).eval (Env.ofMachine st2.data []) = (Val.dst (p + 128)).val (F m) := by role [h2.roles.2.1]
    refine h2.branch (ρ' := [(.rdi, .dst (p + 128)), (.rdx, .dst ((F m).n - 128)), (.rsi, .diff 0), (.rax, .num 0)]) hp w112 (by decide)
      (fun g hg ↦ ⟨(hg _ _ rfl).trans hrdi, kreg hg rfl h2.roles.2.2.1, kreg hg rfl h2.roles.2.2.2.1, kreg hg rfl h2.roles.2.2.2.2.1, trivial⟩) (fun hc st3 h3 _ ↦ ?_) (fun hc st3 h3 _ ↦ ?_)
    all_goals
      have e1 := toNat_ofInt_add hD (show 0 ≤ p + 128 by omega) (show p + 128 < (F m).n by omega)
      have e2 := toNat_ofInt_add hD (show 0 ≤ ((F m).n : Int) - 128 by omega) (show ((F m).n : Int) - 128 < (F m).n by omega)
      rw [jb_eval, hrdi, show Sym.eval (Env.ofMachine st2.data []) (.reg .rdx) = (Val.dst ((F m).n - 128)).val (F m) from h2.roles.2.2.1] at hc
    · have hc := of_decide_eq_true hc
      simp only [Val.val] at hc
      exact loop hp he h256 N (by omega) (by omega) (by omega) h3 hS'
    · have hc := of_decide_eq_false hc
      simp only [Val.val] at hc
      obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p + 256 - (F m).n by omega)
      have hv : (Sym.bin .sub .W64 (.reg .rdi) (.reg .rdx)).eval (Env.ofMachine st3.data []) = (Val.num x).val (F m) := by
        rw [← hx]
        have r1 : p + 256 - (F m).n = (p + 128) - ((F m).n - 128) := by omega
        rw [r1, ev_sub]
        show st3.data.regs.get64 .rdi - st3.data.regs.get64 .rdx = _
        rw [h3.roles.1, h3.roles.2.1]
        simp only [Val.val, ofInt_sub']
        exact sub_cancel_left' ..
      have hvn := of_num hv (by omega)
      refine h3.branch (ρ' := [(.rdi, .num x), (.rdx, .dst ((F m).n - 128)), (.rsi, .diff 0), (.rax, .num 0)]) hp w115 (by decide)
        (fun g hg ↦ ⟨(hg _ _ rfl).trans hv, kreg hg rfl h3.roles.2.1, kreg hg rfl h3.roles.2.2.1, kreg hg rfl h3.roles.2.2.2.1, trivial⟩) (fun hc st4 h4 _ ↦ ?_) (fun hc st4 h4 _ ↦ ?_)
      · rw [jae_lit hvn (by omega) (by decide), decide_eq_true_eq] at hc
        exact rest32 hp he (h4.conv ⟨h4.roles.2.1, h4.roles.2.2.1, trivial⟩) h256 fun j j0 j1 ↦ hS' j j0 (by omega)
      · exact rest hp he h4 h256 (by omega) fun j j0 j1 ↦ hS' j j0 (by omega)

omit [Host] in
/-- The loop's first address: the first multiple of 32 above the first 96 bytes. -/
theorem start_eval (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 18446744073709551488 = x + BitVec.ofInt 64 (128 - (x.toNat % 32 : Nat)) := by
  have h := and_high x 5 (by decide)
  have hx := x.isLt
  have e : (x &&& BitVec.ofNat 64 18446744073709551584) = x - BitVec.ofNat 64 (x.toNat % 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (18446744073709551584 : Nat) = 2 ^ 64 - 2 ^ 5 from rfl, h, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, ofInt_sub', BitVec.ofInt_natCast]
  generalize BitVec.ofNat 64 (x.toNat % 32) = r
  rw [show BitVec.ofInt 64 128 = 128#64 from rfl]
  bv_omega

/-- **32 bytes and more.** -/
theorem large (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 3 (ρ0 m) V st) (h1 : 32 ≤ (F m).n) : Eventually (step1 Host.exe) (Post m) st := by
  have hn : (F m).n < 2 ^ 64 := (reg m .rdx).isLt
  have hrdx : ∀ {i V st}, CAt (F m) m k i ((.rax, .num 0) :: ρ0 m) V st → (Sym.eval (Env.ofMachine st.data []) (.reg .rdx)).toNat = (F m).n := fun h ↦ of_num h.roles.2.2.2.1 hn
  refine h.ops he.ok hp (ds := (code.drop 3).take 2) (ops := [.load .W256 .mm1 ⟨.rsi, none, 0⟩, .cmp .W256 .mm1 ⟨.rdi, none, 0⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine h1'.test32 (q := .rax) (r := .ymm .mm1) hp rfl (by rfl) (.inr rfl) rfl w6 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st2 h2 e ↦ ?_
  · exact exit0 hp he (h'.conv ⟨h'.roles.1, h'.roles.2.1, trivial⟩) (Int.le_refl 0) (fun t ht ↦ .inl (by omega)) (fun t _ h ↦ same_of h (by off)) hm
  have s1 := span e (b := 0) (by off)
  refine h2.branch hp w8 (by decide) (fun g hg ↦ kept h2.roles rfl hg) (fun hc st3 h3 _ ↦ ?_) fun hc st3 h3 _ ↦ ?_
  all_goals
    rw [jbe_eval, hrdx h2] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, ev_lit, BitVec.toNat_ofNat] at hc
  · exact last32 hp he (h3.conv h3.roles.2) h1 (by omega) fun j j0 j1 ↦ s1 j j0 (by omega)
  refine h3.ops he.ok hp (ds := (code.drop 10).take 2) (ops := [.load .W256 .mm2 ⟨.rsi, none, 32⟩, .cmp .W256 .mm2 ⟨.rdi, none, 32⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine h1'.test32 (q := .rax) (r := .ymm .mm2) hp rfl (by rfl) (.inr rfl) rfl w13 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st2 h2 e ↦ ?_
  · exact exit32 hp he (h'.conv ⟨h'.roles.1, h'.roles.2.1, trivial⟩) (Int.le_refl 0) (by omega) (fun t _ h ↦ same_of h (by off)) hm
  have s2 := span e (b := 32) (by off)
  refine h2.branch hp w15 (by decide) (fun g hg ↦ kept h2.roles rfl hg) (fun hc st3 h3 _ ↦ ?_) fun hc st3 h3 _ ↦ ?_
  all_goals
    rw [jbe_eval, hrdx h2] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, ev_lit, BitVec.toNat_ofNat] at hc
  · refine h3.ops he.ok hp (ds := (code.drop 154).take 2) (ops := [.load .W256 .mm1 ⟨.rsi, some .rdx, 18446744073709551552⟩, .cmp .W256 .mm1 ⟨.rdi, some .rdx, 18446744073709551552⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
    · cg [ρ0]
    refine h1'.test32 (q := .rax) (r := .ymm .mm1) hp rfl (by rfl) (.inr rfl) rfl w157 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st2 h2 e ↦ ?_
    · exact exit_n64 hp he h' (by omega) (by omega) (hm.of fun t _ h ↦ same_of h (by off))
    · refine last32 hp he (h2.conv h2.roles.2) h1 (by omega) fun j j0 j1 ↦ ?_
      by_cases c1 : j < 32
      · exact s1 j j0 (by omega)
      by_cases c2 : j < 64
      · exact s2 j (by omega) (by omega)
      · exact span e (b := (F m).n - 64) (by off) j (by omega) (by omega)
  refine h3.ops he.ok hp (ds := (code.drop 17).take 2) (ops := [.load .W256 .mm3 ⟨.rsi, none, 64⟩, .cmp .W256 .mm3 ⟨.rdi, none, 64⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine h1'.test32 (q := .rax) (r := .ymm .mm3) hp rfl (by rfl) (.inr rfl) rfl w20 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st2 h2 e ↦ ?_
  · exact exit64 hp he (h'.conv ⟨h'.roles.1, h'.roles.2.1, trivial⟩) (Int.le_refl 0) (by omega) (fun t _ h ↦ same_of h (by off)) hm
  have s3 := span e (b := 64) (by off)
  refine h2.ops he.ok hp (ds := (code.drop 22).take 2) (ops := [.load .W256 .mm4 ⟨.rsi, none, 96⟩, .cmp .W256 .mm4 ⟨.rdi, none, 96⟩]) rfl rfl ?_ fun st1 h1' _ ↦ ?_
  · cg [ρ0]
  refine h1'.test32 (q := .rcx) (r := .ymm .mm4) hp rfl (by rfl) (.inl rfl) rfl w25 (by decide) (fun d g hr hg ↦ kept hr rfl hg) (fun st1 h' hm ↦ ?_) fun st2 h2 e ↦ ?_
  · exact exit96 hp he (h'.conv ⟨h'.roles.2.1, h'.roles.2.2.1, trivial⟩) (Int.le_refl 0) (by omega) (hm.of fun t _ h ↦ same_of h (by off))
  have s4 := span e (b := 96) (by off)
  have h2 := h2.conv h2.roles.2
  have s : ∀ j : Int, 0 ≤ j → j < 128 → (F m).same j := fun j j0 j1 ↦ by
    by_cases c1 : j < 32
    · exact s1 j j0 (by omega)
    by_cases c2 : j < 64
    · exact s2 j (by omega) (by omega)
    by_cases c3 : j < 96
    · exact s3 j (by omega) (by omega)
    · exact s4 j (by omega) (by omega)
  refine h2.branch hp w27 (by decide) (fun g hg ↦ kept h2.roles rfl hg) (fun hc st3 h3 _ ↦ ?_) fun hc st3 h3 _ ↦ ?_
  all_goals
    rw [ja_eval, hrdx h2] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, ev_lit, BitVec.toNat_ofNat] at hc
  · refine h3.one (ρ' := [(.rdi, .dst (128 - ((reg m .rdi).toNat % 32 : Nat))), (.rdx, .dst ((F m).n - 128)), (.rsi, .diff 0), (.rax, .num 0)]) hp w93 (by decide) (fun g hg ↦ ⟨?_, ?_, ?_, kreg hg rfl h3.roles.1, trivial⟩)
      fun st4 h4 _ ↦ loop hp he (by omega) (F m).n (by omega) (by omega) (by omega) h4 fun j j0 j1 ↦ s j j0 (by omega)
    all_goals
      dsimp only
      rw [hg _ _ rfl]
    · have e0 : st3.data.regs.get64 .rdi = reg m .rdi := h3.roles.2.1.trans (BitVec.add_zero _)
      show (st3.data.regs.get64 .rdi &&& _) - _ = _
      rw [e0]
      exact start_eval _
    · role [h3.roles.2.1, h3.roles.2.2.2.1]
    · role [h3.roles.2.1, h3.roles.2.2.1]
  · exact last128 hp he h3 (by omega) (by omega) s

end

end ProverGlibc.Memcmp
