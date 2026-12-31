module

public import ProverGlibc.Memset.Common
public meta import ProverGlibc.Memset.Common
public meta import ProverGlibc.Frame
public meta import ProverGlibc.Text.Memset
import ProverAsm.Heavy

/-!
# glibc's `memset`

`memset_run`: placed anywhere, from every state that satisfies `Entry`, the text returns with each byte of the destination set to the low byte of the second argument.

- `upto64`, `above64`: 32 bytes and more, with the ends stored at once and a loop between them (`loop`, `last`).
- `stosb`: `rep stosb` above glibc's threshold for it. `nt`: the non-temporal loop above its own.
- `small`: fewer than 32 bytes.
-/

namespace ProverGlibc.Memset

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memset

public section

sym_walk w0 := run code jt [1] 0 gprInit
sym_walk w2 := run code jt [5, 62] 2 gprInit
sym_walk w6 := run code jt [8, 19] 6 gprInit
sym_walk w19 := run code jt [21, 51] 19 (gprInit [8] [("__x86_rep_stosb_threshold", 0)])
sym_walk w23 := run code jt [13, 26] 23 gprInit
sym_walk w28 := run code jt [34, 43] 28 gprInit
sym_walk w38 := run code jt [34, 43] 38 gprInit
sym_walk w51 := run code jt [98, 53] 51 (gprInit [8] [("__x86_memset_non_temporal_threshold", 0)])
sym_walk w53 := run code jt [56] 53 gprInit
sym_walk w57 := run code jt [58] 57 gprInit
sym_walk w63 := run code jt [72, 74, 77, 82, 87, 92] 63 gprInit
sym_walk w99 := run code jt [103] 99 gprInit
sym_walk w107 := run code jt [103, 110] 107 gprInit
vec_ops o8 := code 8 2
vec_ops o13 := code 13 2
vec_ops o21 := code 21 2
vec_ops o26 := code 26 2
vec_ops o34 := code 34 4
vec_ops o43 := code 43 4
vec_ops o73 := code 73 1
vec_ops o77 := code 77 2
vec_ops o98 := code 98 1
vec_ops o103 := code 103 4
vec_ops o110 := code 110 5

/-- `offf [...]`: what a run of a fill's stores asks, by linear arithmetic. -/
macro "offf" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (offsets [FGoods, VOp.FGood, VF, Nat.le_refl, $ls,*]; (repeat' apply And.intro) <;> (intros; first | omega | decide)))

variable [Host] {k : Nat} {m : MachineData}

omit [Host] in
/-- A register that a stretch keeps. -/
theorem same [Kraken.Labels] {d d' : MachineData} {S : SState} (hm : Match (Env.ofMachine d []) S d') {r : Reg64} (h : S.reg r = some (.reg r)) : d'.regs.get64 r = d.regs.get64 r := hm.regs r _ h

omit [Host] in
theorem fill (m : MachineData) : (F m).fill = some (byte m) := rfl

omit [Host] in
theorem n_lt (m : MachineData) : (F m).n < 2 ^ 64 := (reg m .rdx).isLt

omit [Host] in
theorem dx {ρ : Roles} {g : Reg64 → BitVec 64} (h : ρ.Ok (F m) g) (hr : ρ.lookup .rdx = some (.num (F m).n)) : (g .rdx).toNat = (F m).n := of_num (h.lookup hr) (n_lt m)

/-- At least 32 bytes: up to 64 of them are two stores; above, the next test. -/
theorem upto64 (hp : Placed code k) (he : Entry m) (h32 : 32 ≤ (F m).n) {st : MachineState} (h : Start m k 6 32 st)
    (hR : ∀ st', Start m k 19 32 st' → 64 < (F m).n → Eventually (step1 Host.exe) (Post m) st') : Eventually (step1 Host.exe) (Post m) st := by
  have hx : ((Sym.reg .rdx).eval (Env.ofMachine st.data [])).toNat = (F m).n := dx h.roles rfl
  refine walk0 hp w6 (by decide) ⟨trivial, trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  all_goals
    have hc := h'.2.1.1
    dsimp only at hc
    rw [ja_eval, hx] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    have ha : At (F m) m k _ (ρ0 m) (VF 32) (fun _ ↦ False) st' := ⟨h'.2.2, h.tr.walk rfl h'.1 (by decide) hq.df,
      ⟨(h'.1.regs .rdi _ rfl).trans h.roles.1, (h'.1.regs .rax _ rfl).trans h.roles.2.1, (h'.1.regs .rdx _ rfl).trans h.roles.2.2.1, trivial⟩, h.inv.quiet hq⟩
  · exact hR _ ⟨ha, hq.dmem.trans h.dmem, (h'.1.regs .rsi _ rfl).trans h.rsi⟩ hc
  · have hc : (F m).n ≤ 64 := Nat.not_lt.mp hc
    refine ha.fops hp he.ok (fill m) o8.eq rfl ?_ fun st1 _ h1 ↦ h1.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    · offf [o8, ρ0]
    · offs [o8, ρ0]

/-- The last 128 bytes, after the loop. -/
theorem last (hp : Placed code k) (he : Entry m) {ρ : Roles} (hρ : ρ.lookup .rdi = some (.dst ((F m).n + -128))) {C : Int → Prop} {st : MachineState} (h : At (F m) m k 43 ρ (VF 32) C st)
    (h128 : 128 ≤ (F m).n) (hC : ∀ j : Int, 0 ≤ j → j < (F m).n + -128 → C j) : Eventually (step1 Host.exe) (Post m) st := by
  have h := h.conv (ρ' := [(.rdi, .dst ((F m).n + -128))]) ⟨h.roles.lookup hρ, trivial⟩ (fun _ _ h ↦ h) fun _ ↦ Iff.rfl
  refine h.fops hp he.ok (fill m) o43.eq rfl ?_ fun st1 _ h1 ↦ h1.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
  · offf [o43]
  · have := hC j j0
    offsets [o43]
    by_cases h' : j < (F m).n + -128
    · simp only [this h', true_or]
    · omega

/-- The loop of 128 bytes, at the next offset `p`. -/
theorem loop (hp : Placed code k) (he : Entry m) : ∀ (N : Nat) {p : Int} {st : MachineState}, (F m).n - p ≤ N → 0 ≤ p → p + 128 < (F m).n → ((F m).D.toNat + p) % 32 = 0 →
    At (F m) m k 34 [(.rdx, .dst p), (.rdi, .dst ((F m).n + -128))] (VF 32) (fun j ↦ 0 ≤ j ∧ (j < 128 ∨ j < p)) st → Eventually (step1 Host.exe) (Post m) st
  | 0, p, st, hN, h0, h1, h2, h => by omega
  | N + 1, p, st, hN, h0, h1, h2, h => by
    have hD := he.ok.wrapD
    refine h.fops hp he.ok (fill m) o34.eq rfl ?_ fun st1 _ h1' ↦ ?_
    · offf [o34]
    obtain ⟨g1, g2, -⟩ := h1'.roles
    dsimp only at g1 g2
    have e : (Sym.bin .sub .W64 (.reg .rdx) (.lit 18446744073709551488)).eval (Env.ofMachine st1.data []) = (F m).D + BitVec.ofInt 64 (p + 128) := by role [g1]
    have t1 := toNat_ofInt_add (o := p + 128) hD (by omega) h1
    have t2 := toNat_ofInt_add (o := (F m).n + -128) hD (by omega) (by omega)
    refine At.branch (ρ' := [(.rdx, .dst (p + 128)), (.rdi, .dst ((F m).n + -128))]) h1' hp w38 (by decide) (fun g hg ↦ ⟨(hg _ _ rfl).trans e, (hg .rdi _ rfl).trans g2, trivial⟩)
      (fun hc st2 h2' ↦ ?_) fun hc st2 h2' ↦ ?_
    all_goals
      rw [jb_eval, e, show (Sym.reg .rdi).eval (Env.ofMachine st1.data []) = (F m).D + BitVec.ofInt 64 ((F m).n + -128) from g2] at hc
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · exact loop hp he N (by omega) (by omega) (by omega) (by omega) (h2'.conv h2'.roles (fun _ _ h ↦ h) fun j ↦ by offs [o34])
    · refine last hp he rfl h2' (by omega) fun j j0 j1 ↦ ?_
      offs [o34]

/-- **More than 64 bytes, by the loop.** -/
theorem above64 (hp : Placed code k) (he : Entry m) (h64 : 64 < (F m).n) {st : MachineState} (h : Start m k 21 32 st) : Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  refine h.fops hp he.ok (fill m) o21.eq rfl ?_ fun st1 _ h1 ↦ ?_
  · offf [o21, ρ0]
  obtain ⟨g1, g2, g3, -⟩ := h1.roles
  dsimp only at g1 g2 g3
  have hx : ((Sym.reg .rdx).eval (Env.ofMachine st1.data [])).toNat = (F m).n := dx h1.roles rfl
  refine At.branch (ρ' := [(.rdi, .dst (F m).n), (.rax, .dst 0), (.rdx, .num (F m).n)]) h1 hp w23 (by decide)
    (fun g hg ↦ ⟨(hg .rdi _ rfl).trans (by role [g1, g3]), (hg .rax _ rfl).trans g2, (hg .rdx _ rfl).trans g3, trivial⟩) (fun hc st2 h2 ↦ ?_) fun hc st2 h2 ↦ ?_
  all_goals
    rw [jbe_eval, hx] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · have hc : (F m).n ≤ 128 := hc
    refine h2.fops hp he.ok (fill m) o13.eq rfl ?_ fun st3 _ h3 ↦ h3.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    · offf [o13]
    · offs [o21, o13, ρ0]
  have hc : 128 < (F m).n := Nat.not_le.mp hc
  refine h2.fops hp he.ok (fill m) o26.eq rfl ?_ fun st3 _ h3 ↦ ?_
  · offf [o26]
  obtain ⟨g1, g2, g3, -⟩ := h3.roles
  dsimp only at g1 g2 g3
  have hx : ((Sym.reg .rdx).eval (Env.ofMachine st3.data [])).toNat = (F m).n := dx h3.roles rfl
  refine walk0 hp w28 (by decide) ⟨trivial, trivial, trivial⟩ h3.pc ⟨fun st4 h4 hq ↦ ?_, fun st4 h4 hq ↦ ?_, trivial⟩
  all_goals
    have hc' := h4.2.1.1
    dsimp only at hc'
    rw [jbe_eval, hx] at hc'
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc'
    have r1 : st4.data.regs.get64 .rdi = (Val.dst ((F m).n + -128)).val (F m) := (h4.1.regs .rdi _ rfl).trans (by role [g1])
    have ht := h3.tr.walk rfl h4.1 (by decide) hq.df
    have hI := h3.inv.quiet hq
  · refine last (ρ := [(.rdi, .dst ((F m).n + -128))]) hp he rfl ⟨h4.2.2, ht, ⟨r1, trivial⟩, hI⟩ (by omega) fun j j0 j1 ↦ ?_
    have hc' : (F m).n ≤ 256 := hc'
    offs [o21, o26, ρ0]
  · have hc' : 256 < (F m).n := Nat.not_le.mp hc'
    -- the first multiple of 32 above the first 96 bytes
    have t := toNat_ofInt_add (o := 128) hD (by omega) (by omega)
    have hand := and_high ((F m).D + BitVec.ofInt 64 128) 5 (by decide)
    obtain ⟨p, hp0⟩ : ∃ p : Int, p = 128 - (((F m).D.toNat + 128) % 32 : Nat) := ⟨_, rfl⟩
    have hadr : ((F m).D + BitVec.ofInt 64 128) &&& 18446744073709551584#64 = (F m).D + BitVec.ofInt 64 p := by
      apply BitVec.eq_of_toNat_eq
      have := toNat_ofInt_add (o := p) hD (by omega) (by omega)
      rw [show (18446744073709551584#64) = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 5) from rfl, hand]
      omega
    have r2 : st4.data.regs.get64 .rdx = (Val.dst p).val (F m) := (h4.1.regs .rdx _ rfl).trans (by
      show ext .W64 (low .W64 ((Sym.bin .add .W64 (.reg .rax) (.lit 128)).eval (Env.ofMachine st3.data [])) &&& low .W64 18446744073709551584#64) = _
      rw [show (Sym.bin .add .W64 (.reg .rax) (.lit 128)).eval (Env.ofMachine st3.data []) = (F m).D + BitVec.ofInt 64 128 by role [g2], low_W64, low_W64, ext_W64]
      exact hadr)
    exact loop hp he (F m).n (p := p) (by omega) (by omega) (by omega) (by omega) (At.conv (ρ := [(.rdx, .dst p), (.rdi, .dst ((F m).n + -128))]) ⟨h4.2.2, ht, ⟨r2, r1, trivial⟩, hI⟩ ⟨r2, r1, trivial⟩ (fun _ _ h ↦ h) fun j ↦ by offs [o21, o26, ρ0])

/-- **`rep stosb`.** -/
theorem stosb (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Start m k 53 32 st) : Eventually (step1 Host.exe) (Post m) st := by
  refine walk0 hp w53 (by decide) ⟨trivial, trivial⟩ h.pc ⟨fun st1 h1 hq ↦ ?_, trivial⟩
  have rdi : st1.data.regs.get64 .rdi = (F m).D := (h1.1.regs .rdi _ rfl).trans (h.roles.1.trans (BitVec.add_zero _))
  have rdx : st1.data.regs.get64 .rdx = (F m).D := (h1.1.regs .rdx _ rfl).trans (h.roles.1.trans (BitVec.add_zero _))
  have rcx : (st1.data.regs.get64 .rcx).toNat = (F m).n := by rw [h1.1.regs .rcx _ rfl]; exact dx h.roles rfl
  have rax : UInt8.ofNat (st1.data.regs.get64 .rax).toNat = byte m := by
    rw [h1.1.regs .rax _ rfl]
    show UInt8.ofNat (((low .W8 (st.data.regs.get64 .rsi)).setWidth 32).setWidth 64).toNat = _
    have e : (low .W8 (st.data.regs.get64 .rsi)).toNat = (st.data.regs.get64 .rsi).toNat % 2 ^ 8 := toNat_low .W8 _
    unfold byte
    rw [h.rsi] at e ⊢
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, e]
    omega
  have hkeep : ∀ r, (calleeSaved r || r == .rsp) = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ by cases r <;> first | exact same h1.1 rfl | cases hr
  obtain ⟨d1, pc⟩ := st1
  obtain rfl : pc = _ := h1.2.2
  refine Eventually.bind (Host.eventually_of_interp (one_at hp (show code[56]? = some repStosb by decide +kernel))
    (post := fun s ↦ s.pc = Host.addrOf (k + 57) ∧ FKept d1 s.data ∧ OInv (F m) (VF 32) (fun j ↦ 0 ≤ j ∧ j < (F m).n) s.data)
    (stosb_all he.ok (fill m) (hq.df.trans (h.tr.df.trans he.df)) rcx rax rdi (h.inv.quiet hq) _ _ fun m' hk hI ↦ ⟨rfl, hk, hI⟩)) ?_
  rintro st2 ⟨p2, k2, I2⟩
  refine walk0 hp w57 (by decide) ⟨trivial, trivial⟩ p2 ⟨fun st3 h3 hq3 ↦ ?_, trivial⟩
  have hkeep3 : ∀ r, (calleeSaved r || r == .rsp) = true → st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ by
    refine Eq.trans ?_ (hkeep r hr)
    cases r <;> first | exact (same h3.1 rfl).trans (k2.regs _ (by decide) (by decide)) | cases hr
  have ht : Track m st3.data := ⟨(h3.1.regs .rax _ rfl).trans ((k2.regs .rdx (by decide) (by decide)).trans rdx), (hkeep3 .rsp rfl).trans h.tr.rsp,
    fun r hr ↦ (hkeep3 r (by rw [hr]; rfl)).trans (h.tr.saved r hr), hq3.df.trans (k2.df.trans (hq.df.trans h.tr.df))⟩
  exact At.done (ρ := []) ⟨h3.2.2, ht, trivial, I2.quiet hq3⟩ hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ⟨j0, j1⟩

/-- The non-temporal loop, at the next offset `p`. -/
theorem nt_loop (hp : Placed code k) (he : Entry m) : ∀ (N : Nat) {p : Int} {st : MachineState}, (F m).n - p ≤ N → 0 ≤ p → p + 128 < (F m).n → ((F m).D.toNat + p) % 32 = 0 →
    At (F m) m k 103 [(.rdi, .dst p), (.rdx, .dst ((F m).n + -128))] (VF 32) (fun j ↦ 0 ≤ j ∧ (j < 32 ∨ j < p)) st → Eventually (step1 Host.exe) (Post m) st
  | 0, p, st, hN, h0, h1, h2, h => by omega
  | N + 1, p, st, hN, h0, h1, h2, h => by
    have hD := he.ok.wrapD
    refine h.fops hp he.ok (fill m) o103.eq rfl ?_ fun st1 _ h1' ↦ ?_
    · offf [o103]
    obtain ⟨g1, g2, -⟩ := h1'.roles
    dsimp only at g1 g2
    have e : (Sym.bin .sub .W64 (.reg .rdi) (.lit 18446744073709551488)).eval (Env.ofMachine st1.data []) = (F m).D + BitVec.ofInt 64 (p + 128) := by role [g1]
    have t1 := toNat_ofInt_add (o := p + 128) hD (by omega) h1
    have t2 := toNat_ofInt_add (o := (F m).n + -128) hD (by omega) (by omega)
    refine At.branch (ρ' := [(.rdi, .dst (p + 128)), (.rdx, .dst ((F m).n + -128))]) h1' hp w107 (by decide) (fun g hg ↦ ⟨(hg _ _ rfl).trans e, (hg .rdx _ rfl).trans g2, trivial⟩)
      (fun hc st2 h2' ↦ ?_) fun hc st2 h2' ↦ ?_
    all_goals
      rw [jb_eval, e, show (Sym.reg .rdx).eval (Env.ofMachine st1.data []) = (F m).D + BitVec.ofInt 64 ((F m).n + -128) from g2] at hc
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    · exact nt_loop hp he N (by omega) (by omega) (by omega) (by omega) (h2'.conv h2'.roles (fun _ _ h ↦ h) fun j ↦ by offs [o103])
    · refine h2'.fops hp he.ok (fill m) o110.eq rfl ?_ fun st3 _ h3 ↦ h3.done hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
      · offf [o110]
      · offs [o103, o110]

/-- **The non-temporal path.** -/
theorem nt (hp : Placed code k) (he : Entry m) (hn : 0x4040 ≤ (F m).n) {st : MachineState} (h : Start m k 98 32 st) : Eventually (step1 Host.exe) (Post m) st := by
  have hD := he.ok.wrapD
  refine h.fops hp he.ok (fill m) o98.eq rfl ?_ fun st1 _ h1 ↦ ?_
  · offf [o98, ρ0]
  obtain ⟨g1, g2, g3, -⟩ := h1.roles
  dsimp only at g1 g2 g3
  have hor := or_low (F m).D 5 (by decide)
  obtain ⟨a, ha⟩ : ∃ a : Nat, a = 32 - (F m).D.toNat % 32 := ⟨_, rfl⟩
  have hadr : (F m).D ||| 31#64 = (F m).D + BitVec.ofInt 64 ((a : Int) + -1) := by
    apply BitVec.eq_of_toNat_eq
    have := toNat_ofInt_add (o := (a : Int) + -1) hD (by omega) (by omega)
    rw [show (31#64) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl, hor]
    omega
  have e : (Sym.bin .or .W64 (.reg .rdi) (.lit 31)).eval (Env.ofMachine st1.data []) = (F m).D + BitVec.ofInt 64 ((a : Int) + -1) := by
    rw [← hadr]
    show st1.data.regs.get64 .rdi ||| 31#64 = _
    rw [g1]
    exact congrArg (· ||| 31#64) (BitVec.add_zero _)
  refine At.walk (ρ' := [(.rdi, .dst a), (.rdx, .dst ((F m).n + -128))]) h1 hp w99 (by decide)
    (fun g hg ↦ ⟨(hg .rdi _ rfl).trans (by role [e]), (hg .rdx _ rfl).trans (by role [g1, g3]), trivial⟩) fun st2 h2 ↦ ?_
  exact nt_loop hp he (F m).n (p := a) (by omega) (by omega) (by omega) (by omega) (h2.conv h2.roles (fun _ _ h ↦ h) fun j ↦ by offs [o98, ρ0])

/-- **32 bytes and more.** -/
theorem big (hp : Placed code k) (he : Entry m) (h32 : 32 ≤ (F m).n) {st : MachineState} (h : Start m k 6 32 st) : Eventually (step1 Host.exe) (Post m) st := by
  have next : ∀ {env : Env} {S : SState} {st st' : MachineState} {i j : Nat}, Start m k i 32 st → env.regs = st.data.regs.get64 → Match env S st'.data → keepsT S = true →
      S.reg .rdi = some (.reg .rdi) → S.reg .rdx = some (.reg .rdx) → S.reg .rsi = some (.reg .rsi) → Quiet st.data st'.data → st'.pc = Host.addrOf (k + j) → Start m k j 32 st' := by
    intro env S st st' i j h hr hm hk h1 h2 h3 hq hpc
    have ht := h.tr.walk hr hm hk hq.df
    exact ⟨⟨hpc, ht, ⟨(hm.regs _ _ h1).trans ((congrFun hr .rdi).trans h.roles.1), ht.rax.trans (BitVec.add_zero _).symm, (hm.regs _ _ h2).trans ((congrFun hr .rdx).trans h.roles.2.2.1), trivial⟩,
      h.inv.quiet hq⟩, hq.dmem.trans h.dmem, (hm.regs _ _ h3).trans ((congrFun hr .rsi).trans h.rsi)⟩
  refine upto64 hp he h32 h fun st1 h1 h64 ↦ ?_
  obtain ⟨v, -, hw⟩ := he.stosb
  refine walk1 hp w19 (by decide) (hw.of_dmem h1.dmem) ⟨trivial, trivial, trivial⟩ h1.pc ⟨fun st2 h2 hq ↦ ?_, fun st2 h2 hq ↦ ?_, trivial⟩
  · have h2 := next h1 rfl h2.1 (by decide) rfl rfl rfl hq h2.2.2
    obtain ⟨v', hv1, hv2, hw'⟩ := he.nt
    have hw' := hw'.of_dmem h2.dmem
    refine walk1 hp w51 (by decide) hw' ⟨trivial, trivial, trivial⟩ h2.pc ⟨fun st3 h3 hq3 ↦ ?_, fun st3 h3 hq3 ↦ ?_, trivial⟩
    · have hc := h3.2.1.1
      replace hc : (!((SBool.cmp .ult .W64 (.reg .rdx) (.load 0 0 8)).eval (wordEnv st2.data "__x86_memset_non_temporal_threshold" 8))) = true := hc
      rw [jb_eval, word_eval hw', Bool.not_eq_true', decide_eq_false_iff_not, show ((Sym.reg .rdx).eval (wordEnv st2.data "__x86_memset_non_temporal_threshold" 8)).toNat = (F m).n from dx h2.roles rfl,
        BitVec.toNat_ofNat] at hc
      exact nt hp he (by omega) (next h2 rfl h3.1 (by decide) rfl rfl rfl hq3 h3.2.2)
    · exact stosb hp he (next h2 rfl h3.1 (by decide) rfl rfl rfl hq3 h3.2.2)
  · exact above64 hp he h64 (next h1 rfl h2.1 (by decide) rfl rfl rfl hq h2.2.2)

/-! ## Fewer than 32 bytes -/

omit [Host] in
theorem and_ev [Kraken.Labels] {env : Env} (a b : SBool) : (a.and b).eval env = (a.eval env && b.eval env) := rfl

omit [Host] in
theorem not_ev [Kraken.Labels] {env : Env} (a : SBool) : a.not.eval env = !a.eval env := rfl

omit [Host] in
/-- `jge` after a 32-bit comparison of a small length. -/
theorem jge32 [Kraken.Labels] {env : Env} {n c : Nat} (h : env.regs .rdx = BitVec.ofNat 64 n) (hn : n < 32) (hc : c = 1 ∨ c = 4 ∨ c = 8 ∨ c = 16) :
    ((SBool.msb .W32 (.bin .sub .W32 (.reg .rdx) (.lit c))).beq (.cmp .subV .W32 (.reg .rdx) (.lit c))).eval env = decide (c ≤ n) := by
  simp only [SBool.eval, Sym.eval, h]
  clear h
  revert n
  rcases hc with rfl | rfl | rfl | rfl <;> decide

omit [Host] in
theorem je32 [Kraken.Labels] {env : Env} {n : Nat} (h : env.regs .rdx = BitVec.ofNat 64 n) (hn : n < 32) : (SBool.cmp .eq .W32 (.reg .rdx) (.lit 1)).eval env = decide (n = 1) := by
  simp only [SBool.eval, Sym.eval, h]
  clear h
  revert n
  decide

omit [Host] in
/-- The second argument's low byte is right for each offset. -/
theorem sil {st : MachineState} (h : st.data.regs.get64 .rsi = reg m .rsi) (o : Int) : HoldsR (F m) st.data.regs .rsi .W8 o := fun i hi ↦ by
  obtain rfl : i = 0 := by simp only [Width.bytes] at hi; omega
  rw [Frame.byte_fill (fill m)]
  unfold zb lowz byte
  apply UInt8.toNat_inj.mp
  rw [get_low, BitVec.toNat_setWidth, h]
  simp only [UInt8.toNat_ofNat']
  have e : (low .W8 (reg m .rsi)).toNat = (reg m .rsi).toNat % 2 ^ 8 := toNat_low .W8 _
  show ((low .W8 (reg m .rsi)).toNat % 2 ^ 512 / 2 ^ (8 * 0)) % 2 ^ 8 = _
  rw [e]
  omega

omit [Host] in
theorem last_dst (m : MachineData) (c : BitVec 64) (o : Int) (ho : (F m).n + c.toInt = o) : Adr.val (ρ0 m) ⟨.rdi, some .rdx, c⟩ = some (.dst o) := by
  subst ho
  show some (Val.dst (0 + ((F m).n + c.toInt))) = _
  rw [Int.zero_add]

/-- **Fewer than 32 bytes.** -/
theorem small (hp : Placed code k) (he : Entry m) (h32 : (F m).n < 32) {st : MachineState} (h : Start m k 63 16 st) : Eventually (step1 Host.exe) (Post m) st := by
  have hdx : (Env.ofMachine st.data []).regs .rdx = BitVec.ofNat 64 (F m).n := h.roles.2.2.1.trans (BitVec.ofInt_natCast ..)
  have next : ∀ {S : SState} {st' : MachineState} {j : Nat}, Match (Env.ofMachine st.data []) S st'.data → keepsT S = true →
      S.reg .rdi = some (.reg .rdi) → S.reg .rdx = some (.reg .rdx) → S.reg .rsi = some (.reg .rsi) → Quiet st.data st'.data → st'.pc = Host.addrOf (k + j) →
      At (F m) m k j (ρ0 m) (VF 16) (fun _ ↦ False) st' ∧ st'.data.regs.get64 .rsi = reg m .rsi := by
    intro S st' j hm hk h1 h2 h3 hq hpc
    have ht := h.tr.walk rfl hm hk hq.df
    exact ⟨⟨hpc, ht, ⟨(hm.regs _ _ h1).trans h.roles.1, ht.rax.trans (BitVec.add_zero _).symm, (hm.regs _ _ h2).trans h.roles.2.2.1, trivial⟩, h.inv.quiet hq⟩, (hm.regs _ _ h3).trans h.rsi⟩
  refine walk0 hp w63 (by decide) ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc
    ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  all_goals
    obtain ⟨ha, hsi⟩ := next h'.1 (by decide) rfl rfl rfl hq h'.2.2
    have hc := h'.2.1
    simp only [CondsOk, AllOf, and_ev, not_ev, jge32 hdx h32 (.inl rfl), jge32 hdx h32 (.inr (.inl rfl)), jge32 hdx h32 (.inr (.inr (.inl rfl))), jge32 hdx h32 (.inr (.inr (.inr rfl))),
      je32 hdx h32, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false'] at hc
  · refine ha.fops hp he.ok (fill m) o77.eq rfl ?_ fun st1 _ h1 ↦ h1.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    · offf [o77, ρ0]
    · offs [o77, ρ0]
  · refine ha.mstore hp he.ok (fill m) (w := .W64) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((8 : Nat) : Int) ≤ _; omega) fun st1 h1 ↦ ?_
    refine h1.mstore hp he.ok (fill m) (w := .W64) (o := (F m).n - 8) (by rfl) (last_dst m _ _ rfl) (by omega) (by show _ + ((8 : Nat) : Int) ≤ _; omega) fun st2 h2 ↦ ?_
    refine h2.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    simp only [Width.bytes]
    omega
  · refine ha.mstore hp he.ok (fill m) (w := .W32) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((4 : Nat) : Int) ≤ _; omega) fun st1 h1 ↦ ?_
    refine h1.mstore hp he.ok (fill m) (w := .W32) (o := (F m).n - 4) (by rfl) (last_dst m _ _ rfl) (by omega) (by show _ + ((4 : Nat) : Int) ≤ _; omega) fun st2 h2 ↦ ?_
    refine h2.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    simp only [Width.bytes]
    omega
  · refine ha.sstore hp he.ok (w := .W8) (r := .rsi) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((1 : Nat) : Int) ≤ _; omega) (sil hsi _) fun st1 h1 e1 ↦ ?_
    refine h1.sstore hp he.ok (w := .W8) (r := .rsi) (o := 1) (by rfl) (by rfl) (by omega) (by show _ + ((1 : Nat) : Int) ≤ _; omega) (sil (by rw [e1]; exact hsi) _) fun st2 h2 e2 ↦ ?_
    refine h2.sstore hp he.ok (w := .W8) (r := .rsi) (o := (F m).n - 1) (by rfl) (last_dst m _ _ rfl) (by omega) (by show _ + ((1 : Nat) : Int) ≤ _; omega) (sil (by rw [e2, e1]; exact hsi) _)
      fun st3 h3 _ ↦ ?_
    refine h3.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    simp only [Width.bytes]
    omega
  · exact ha.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ by omega
  · refine ha.sstore hp he.ok (w := .W8) (r := .rsi) (o := 0) (by rfl) (by rfl) (by omega) (by show _ + ((1 : Nat) : Int) ≤ _; omega) (sil hsi _) fun st1 h1 _ ↦ ?_
    refine h1.fops hp he.ok (fill m) o73.eq rfl ⟨trivial, trivial⟩ fun st2 _ h2 ↦ h2.done1 hp he.toCall (by decide +kernel) fun j j0 j1 ↦ ?_
    refine .inr ?_
    simp only [Width.bytes]
    omega

/-- **glibc's `memset` sets the bytes.** -/
theorem memset_run {m : MachineData} (hp : Placed code k) (he : Entry m) : Eventually (step1 Host.exe) (Post m) ⟨m, Host.addrOf k⟩ := by
  refine walk0 (st := ⟨m, Host.addrOf k⟩) hp w0 (by decide) ⟨trivial, trivial⟩ rfl ⟨fun st0 h0 hq0 ↦ ?_, trivial⟩
  have r0 : ∀ r, st0.data.regs.get64 r = m.regs.get64 r := fun r ↦ h0.1.regs r (.reg r) (by cases r <;> rfl)
  obtain ⟨d0, pc⟩ := st0
  obtain rfl : pc = _ := h0.2.2
  refine movd_then hp (r := .mm0) (q := .rsi) (by decide +kernel) fun d1 e1 e2 e3 z1 ↦ ?_
  have r1 : ∀ r, d1.regs.get64 r = m.regs.get64 r := fun r ↦ by rw [e1]; exact r0 r
  refine walk0 hp w2 (by decide) ⟨trivial, trivial, trivial⟩ rfl ⟨fun st2 h2 hq ↦ ?_, fun st2 h2 hq ↦ ?_, trivial⟩
  all_goals
    have hdm : st2.data.dmem = m.dmem := hq.dmem.trans (e2.trans hq0.dmem)
    have rsi : st2.data.regs.get64 .rsi = reg m .rsi := (h2.1.regs .rsi _ rfl).trans (r1 .rsi)
    have ht : Track m st2.data := ⟨(h2.1.regs .rax _ rfl).trans (r1 .rdi), (h2.1.regs .rsp _ rfl).trans (r1 .rsp),
      fun r hr ↦ (by cases r <;> first | exact (same h2.1 rfl).trans (r1 _) | cases hr), hq.df.trans (e3.trans hq0.df)⟩
    have ha : At (F m) m k _ (ρ0 m) (fun _ ↦ none) (fun _ ↦ False) st2 := ⟨h2.2.2, ht, ⟨((h2.1.regs .rdi _ rfl).trans (r1 .rdi)).trans (BitVec.add_zero _).symm, ht.rax.trans (BitVec.add_zero _).symm,
      ((h2.1.regs .rdx _ rfl).trans (r1 .rdx)).trans (num_of rfl), trivial⟩, OInv.start (F m) _ hdm⟩
    have hz : zb (st2.data.zmms.get512 .mm0) 0 = byte m := by rw [hq.zmms, z1, r0]; rfl
    have hc := h2.2.1.1
    dsimp only at hc
    rw [jb_eval, show ((Sym.reg .rdx).eval (Env.ofMachine d1 [])).toNat = (F m).n by show (d1.regs.get64 .rdx).toNat = _; rw [r1]; rfl] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    have dm : ∀ {st3 : MachineState} {i w : Nat}, At (F m) m k i (ρ0 m) (VF w) (fun _ ↦ False) st3 → st3.data.dmem = m.dmem := fun h ↦ Std.ExtHashMap.ext_getElem? fun p ↦ by
      have := h.inv.inv.same p fun ⟨_, h, _⟩ ↦ h
      rwa [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?] at this
  · exact ha.bcast hp (fill m) (r := .xmm .mm0) rfl (by decide +kernel) hz fun st3 h3 e3 ↦ small hp he hc ⟨h3, dm h3, by rw [e3]; exact rsi⟩
  · exact ha.bcast hp (fill m) (r := .ymm .mm0) rfl (by decide +kernel) hz fun st3 h3 e3 ↦ big hp he (Nat.not_lt.mp hc) ⟨h3, dm h3, by rw [e3]; exact rsi⟩

end

end ProverGlibc.Memset
