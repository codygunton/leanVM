module

public import ProverGlibc.Memcmp.Common
public meta import ProverGlibc.Memcmp.Common
public meta import ProverGlibc.Frame
public meta import ProverGlibc.Text.Memcmp
import ProverAsm.Heavy

/-!
# Where the strings differ

Each exit takes the index of the first difference from a mask with `tzcnt`, loads that byte of each string and returns their difference.
-/

namespace ProverGlibc.Memcmp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memcmp

public section

sym_walk w49 := run code jt [50] 49 gprInit
sym_walk w52 := run code jt [53] 52 gprInit
sym_walk w57 := run code jt [58] 57 gprInit
sym_walk w60 := run code jt [61] 60 gprInit
sym_walk w65 := run code jt [66] 65 gprInit
sym_walk w68 := run code jt [69] 68 gprInit
sym_walk w76 := run code jt [78, 49] 76 gprInit
sym_walk w79 := run code jt [81, 57] 79 gprInit
sym_walk w82 := run code jt [85, 65] 82 gprInit
sym_walk w85 := run code jt [86] 85 gprInit
sym_walk w88 := run code jt [89] 88 gprInit
sym_walk w171 := run code jt [173] 171 gprInit
sym_walk w175 := run code jt [176] 175 gprInit
sym_walk w180 := run code jt [182] 180 gprInit
sym_walk w184 := run code jt [185] 184 gprInit
sym_walk w189 := run code jt [191] 189 gprInit
sym_walk w193 := run code jt [194] 193 gprInit

variable [Host] {k : Nat} {m : MachineData} {V : VVs} {st : MachineState}

omit [Host] in
/-- A difference decides the comparison. -/
theorem miss {j : Int} (h0 : 0 ≤ j) (hn : j < (F m).n) (h : ¬ (F m).same j) : (F m).same j ↔ ∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j :=
  ⟨fun h' ↦ (h h').elim, fun h' ↦ (h (h' j h0 hn)).elim⟩

omit [Host] in
theorem same_of {i j : Int} (h : (F m).same i) (e : i = j) : (F m).same j := e ▸ h

omit [Host] in
theorem _root_.ProverGlibc.Miss.of {P Q : Nat → Prop} {w : Nat} {x : BitVec 64} (h : Miss P w x) (hQ : ∀ t : Nat, t < w → Q t → P t) : Miss Q w x := ⟨h.1, fun h' ↦ h.2 (hQ _ h.1 h')⟩

omit [Host] in
/-- The offsets that a full mask covers. -/
theorem span {a b : Int} {w : Nat} (h : ∀ t < w, (F m).same (a + (t : Nat))) (e : a = b) : ∀ j, b ≤ j → j < b + w → (F m).same j := fun j h1 h2 ↦ by
  subst e
  have := h (j - a).toNat (by omega)
  exact same_of this (by omega)

/-- **The return of zero**, when no byte differs. -/
theorem done (hp : Placed code k) (he : Entry m) {ρ : Roles} {i : Nat} (h : CAt (F m) m k i ρ V st) (hr : st.data.regs.get64 .rax = 0#64) {ds : List Directive} (hds : ds = vzRet ∨ ds = ret1)
    (hi : (code.drop i).take ds.length = ds) (hall : ∀ j : Int, 0 ≤ j → j < (F m).n → (F m).same j) : Eventually (step1 Host.exe) (Post m) st :=
  h.ret hp hds hi he.stk rfl (by rw [hr]; exact ⟨fun _ ↦ hall, fun _ ↦ rfl⟩)

/-- The registers at an exit: the strings from the offset `a` on. -/
abbrev ρa (a : Int) : Roles := [(.rdi, .dst a), (.rsi, .src a)]

/-- The exit at a difference in the first 32 bytes. -/
theorem exit0 (hp : Placed code k) (he : Entry m) {a : Int} {w : Nat} {P : Nat → Prop} (h : CAt (F m) m k 49 (ρa a) V st) (h0 : 0 ≤ a) (hn : ∀ t : Nat, t < w → a + t < (F m).n ∨ P t)
    (hP : ∀ t : Nat, t < w → (F m).same (a + t) → P t) (hm : Miss P w (st.data.regs.get64 .rax)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rdi, .dst a), (.rsi, .src a), (.rax, .num ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat)]) hp w49 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, num_of ((congrArg BitVec.toNat (hg _ _ rfl)).trans ctz_eval), trivial⟩) fun st1 h1 _ ↦ ?_
  generalize ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat = t at *
  have hlt : a + t < (F m).n := (hn t ht).resolve_right hx
  exact h1.bytes hp he.ok (j := a + (t + 0)) (by omega) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl) (miss (by omega) (by omega) (by rw [Int.add_zero]; exact fun h ↦ hx (hP t ht h))) w52 (by decide) (.inl rfl) rfl he.stk rfl

/-- The exit at a difference in the second 32 bytes. -/
theorem exit32 (hp : Placed code k) (he : Entry m) {a : Int} {P : Nat → Prop} (h : CAt (F m) m k 57 (ρa a) V st) (h0 : 0 ≤ a) (hn : a + 64 ≤ (F m).n)
    (hP : ∀ t : Nat, t < 32 → (F m).same (a + 32 + t) → P t) (hm : Miss P 32 (st.data.regs.get64 .rax)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rdi, .dst a), (.rsi, .src a), (.rax, .num ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat)]) hp w57 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, num_of ((congrArg BitVec.toNat (hg _ _ rfl)).trans ctz_eval), trivial⟩) fun st1 h1 _ ↦ ?_
  generalize ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat = t at *
  exact h1.bytes hp he.ok (j := a + (t + 32)) (by omega) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl)
    (miss (by omega) (by omega) fun h ↦ hx (hP t ht (by rwa [show a + 32 + (t : Int) = a + (t + 32) by omega]))) w60 (by decide) (.inl rfl) rfl he.stk rfl

/-- The exit at a difference in the third 32 bytes. -/
theorem exit64 (hp : Placed code k) (he : Entry m) {a : Int} {P : Nat → Prop} (h : CAt (F m) m k 65 (ρa a) V st) (h0 : 0 ≤ a) (hn : a + 96 ≤ (F m).n)
    (hP : ∀ t : Nat, t < 32 → (F m).same (a + 64 + t) → P t) (hm : Miss P 32 (st.data.regs.get64 .rax)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rdi, .dst a), (.rsi, .src a), (.rax, .num ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat)]) hp w65 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, num_of ((congrArg BitVec.toNat (hg _ _ rfl)).trans ctz_eval), trivial⟩) fun st1 h1 _ ↦ ?_
  generalize ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat = t at *
  exact h1.bytes hp he.ok (j := a + (t + 64)) (by omega) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl)
    (miss (by omega) (by omega) fun h ↦ hx (hP t ht (by rwa [show a + 64 + (t : Int) = a + (t + 64) by omega]))) w68 (by decide) (.inl rfl) rfl he.stk rfl

/-- The exit at a difference in the fourth 32 bytes, with its index from ECX. -/
theorem exit96 (hp : Placed code k) (he : Entry m) {a : Int} (h : CAt (F m) m k 85 (ρa a) V st) (h0 : 0 ≤ a) (hn : a + 128 ≤ (F m).n)
    (hm : Miss (fun t : Nat ↦ (F m).same (a + 96 + t)) 32 (st.data.regs.get64 .rcx)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rdi, .dst a), (.rsi, .src a), (.rcx, .num ((st.data.regs.get64 .rcx).setWidth 32).ctz.toNat)]) hp w85 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, num_of ((congrArg BitVec.toNat (hg _ _ rfl)).trans ctz_eval), trivial⟩) fun st1 h1 _ ↦ ?_
  generalize ((st.data.regs.get64 .rcx).setWidth 32).ctz.toNat = t at *
  exact h1.bytes' hp he.ok (j := a + (t + 96)) (by omega) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl)
    (miss (by omega) (by omega) fun h ↦ hx (show (F m).same (a + 96 + t) by rwa [show a + 96 + (t : Int) = a + (t + 96) by omega])) w88 (by decide) (.inl rfl) rfl he.stk rfl

/-- **A difference in 128 bytes** from the offset `a`: the four masks are taken in turn. ECX has the index of the first difference in any of them. -/
theorem exit128 (hp : Placed code k) (he : Entry m) {a : Int} (h : CAt (F m) m k 75 (ρa a) V st) (h0 : 0 ≤ a) (hn : a + 128 ≤ (F m).n)
    {a1 a2 a3 : Int} (h1 : V .mm1 = some (32, .eqs fun t : Nat ↦ (F m).same (a1 + t))) (h2 : V .mm2 = some (32, .eqs fun t : Nat ↦ (F m).same (a2 + t))) (h3 : V .mm3 = some (32, .eqs fun t : Nat ↦ (F m).same (a3 + t)))
    (e1 : a1 = a) (e2 : a2 = a + 32) (e3 : a3 = a + 64)
    {P : Nat → Prop} (hP : ∀ t : Nat, (F m).same (a + t) → (F m).same (a + 32 + t) → (F m).same (a + 64 + t) → (F m).same (a + 96 + t) → P t) (hm : Miss P 32 (st.data.regs.get64 .rcx)) :
    Eventually (step1 Host.exe) (Post m) st := by
  subst e1 e2 e3
  generalize hx : st.data.regs.get64 .rcx = x at hm
  have h := h.add (hx.trans (num_of (F := F m) rfl))
  refine h.test32 (q := .rax) (r := .ymm .mm1) hp rfl h1 (.inr rfl) rfl w76 (by decide) (fun d g hr hg ↦ kept hr rfl hg)
    (fun st1 h' hm ↦ exit0 hp he (h'.conv h'.roles.2) h0 (fun t ht ↦ .inl (by omega)) (fun _ _ h ↦ h) hm) fun st1 h' e1 ↦ ?_
  refine h'.test32 (q := .rax) (r := .ymm .mm2) hp rfl h2 (.inr rfl) rfl w79 (by decide) (fun d g hr hg ↦ kept hr rfl hg)
    (fun st1 h' hm ↦ exit32 hp he (h'.conv h'.roles.2) h0 (by omega) (fun _ _ h ↦ h) hm) fun st1 h' e2 ↦ ?_
  refine h'.test32 (q := .rax) (r := .ymm .mm3) hp rfl h3 (.inr rfl) rfl w82 (by decide) (fun d g hr hg ↦ kept hr rfl hg)
    (fun st1 h' hm ↦ exit64 hp he (h'.conv h'.roles.2) h0 (by omega) (fun _ _ h ↦ h) hm) fun st1 h' e3 ↦ ?_
  refine exit96 hp he (h'.conv h'.roles.2.2) h0 hn ?_
  have : st1.data.regs.get64 .rcx = x := h'.roles.2.1.trans (num_of (F := F m) rfl).symm
  rw [this]
  exact ⟨hm.1, fun h ↦ hm.2 (hP _ (e1 _ hm.1) (e2 _ hm.1) (e3 _ hm.1) h)⟩

/-- The exit of the last 32 bytes above 256, by an address `a` in RDX and the second string's distance in RSI. -/
theorem exit_end (hp : Placed code k) (he : Entry m) {a : Int} (h : CAt (F m) m k 171 [(.rdx, .dst a), (.rsi, .diff 0)] V st) (h0 : 0 ≤ a + 96) (hn : a + 128 ≤ (F m).n)
    (hm : Miss (fun t : Nat ↦ (F m).same (a + 96 + t)) 32 (st.data.regs.get64 .rax)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rsi, .diff 0), (.rax, .dst (a + ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat))]) hp w171 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.2.1, ?_, trivial⟩) fun st1 h1 _ ↦ ?_
  · dsimp only
    rw [hg _ _ rfl, ev_add, num_of (F := F m) ctz_eval]
    show st.data.regs.get64 .rdx + _ = _
    rw [h.roles.1]
    simp only [Val.val, BitVec.ofInt_add, BitVec.add_assoc]
  generalize ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat = t at *
  exact h1.bytes hp he.ok (j := a + t + 96) (by omega) (by omega) (by rfl) (by rfl) (by show some (Val.src (a + t + (0 + 96))) = _; rfl) rfl (by rfl)
    (miss (by omega) (by omega) fun h ↦ hx (show (F m).same (a + 96 + t) by rwa [show a + 96 + (t : Int) = a + t + 96 by omega])) w175 (by decide) (.inl rfl) rfl he.stk rfl

/-- `add %edx,%eax` after `tzcnt`. -/
theorem idx_eval {d : MachineData} {n : Nat} (hn : n ≤ 128) (hx : d.regs.get64 .rdx = (Val.num n).val (F m)) (ht : ((d.regs.get64 .rax).setWidth 32).ctz.toNat < 32) {v : BitVec 64}
    (hv : v = (Sym.bin .add .W32 (.reg .rdx) (.un .ctz .W32 (.reg .rax))).eval (Env.ofMachine d [])) : v = (Val.num (n + ((d.regs.get64 .rax).setWidth 32).ctz.toNat)).val (F m) := by
  refine num_of (n := n + ((d.regs.get64 .rax).setWidth 32).ctz.toNat) ?_
  rw [hv, add32, ctz_eval, show (Sym.eval (Env.ofMachine d []) (.reg .rdx)).toNat = n from of_num hx (by omega)]
  omega

/-- The exit of the 32 bytes that end 32 bytes before the end. -/
theorem exit_n64 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 180 (ρ0 m) V st) (h1 : 64 ≤ (F m).n) (h2 : (F m).n ≤ 128)
    (hm : Miss (fun t : Nat ↦ (F m).same ((F m).n + -64 + t)) 32 (st.data.regs.get64 .rax)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rdi, .dst 0), (.rsi, .src 0), (.rax, .num ((F m).n + ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat))]) hp w180 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, idx_eval h2 h.roles.2.2.1 ht (hg _ _ rfl), trivial⟩) fun st1 h1 _ ↦ ?_
  generalize ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat = t at *
  exact h1.bytes hp he.ok (j := 0 + ((F m).n + t + -64)) (by omega) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl)
    (miss (by omega) (by omega) fun h ↦ hx (show (F m).same ((F m).n + -64 + t) by rwa [show ((F m).n : Int) + -64 + (t : Int) = 0 + ((F m).n + t + -64) by omega])) w184 (by decide) (.inl rfl) rfl he.stk rfl

/-- The exit of the last 32 bytes. -/
theorem exit_n32 (hp : Placed code k) (he : Entry m) (h : CAt (F m) m k 189 (ρ0 m) V st) (h1 : 32 ≤ (F m).n) (h2 : (F m).n ≤ 128)
    (hm : Miss (fun t : Nat ↦ (F m).same ((F m).n + -32 + t)) 32 (st.data.regs.get64 .rax)) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨ht, hx⟩ := hm
  refine h.one (ρ' := [(.rdi, .dst 0), (.rsi, .src 0), (.rax, .num ((F m).n + ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat))]) hp w189 (by decide)
    (fun g hg ↦ ⟨kreg hg rfl h.roles.1, kreg hg rfl h.roles.2.1, idx_eval h2 h.roles.2.2.1 ht (hg _ _ rfl), trivial⟩) fun st1 h1 _ ↦ ?_
  generalize ((st.data.regs.get64 .rax).setWidth 32).ctz.toNat = t at *
  exact h1.bytes hp he.ok (j := 0 + ((F m).n + t + -32)) (by omega) (by omega) (by rfl) (by rfl) (by rfl) rfl (by rfl)
    (miss (by omega) (by omega) fun h ↦ hx (show (F m).same ((F m).n + -32 + t) by rwa [show ((F m).n : Int) + -32 + (t : Int) = 0 + ((F m).n + t + -32) by omega])) w193 (by decide) (.inl rfl) rfl he.stk rfl

end

end ProverGlibc.Memcmp
