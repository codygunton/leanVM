import ProverX64V3Clmul.Runtime.Threads.Pool.Position
import ProverX64V3Clmul.Runtime.Threads.Pool.Window

/-!
# The entry word stays below its closed bit while open (threads, step 2)

`JoinsBounded r p T` (`Pool/Run.lean`) is what `poolInv_join` needs of a join: where the pool's invariant held up to
the moment, the entry word, while open, is below `2^63 - 1`. Here it is derived (`joinsBounded_of`) from the
worker's loop and from the sites' premise on the generation (`GenSite`).

**A worker's generation discipline.** The loop remembers in R13 the generation it last saw: every load of the
generation is `movq (%r14), %r12; cmpq %r13, %r12`, and only a difference leads to the entry word's load and the join
(195-201); after the exit (205) and after a closed entry word (`js` at 196 to 190) comes `movq %r12, %r13`; R12 and
R13 are callee-saved across `drain` (`EndedT`); the parking path (69-188) keeps R13 (`ParkBack`, part 6's
`park_back_r13`, taken as a premise). So (`gen_moves_between`): **between the first and the third of any three joins
of a worker, the generation moves.** Else, after the first join `a`, every generation value the worker reads is one
`g`: it joins again at most once, on `g` (the join needs R12 = `g` unlike R13), and after that join's exit R13 is `g`
as well, so no load leads to the join again (`JPos`, the worker's place after `a` with its registers, ranked by how
far the worker got: a rank `1` join is the only join, and it leads to rank `2`, never back).

**The sites' premise** (`GenSite`): between two moves of the generation the entry word was closed (thread 0 bumps it
once per opening, after the entry word's `0` lands, and only thread 0 changes it); thread 0's own steps change the
entry word only to a closed one (its close; its stores of `0` land by flushes); at the start an open entry word is
`0`.

**The count** (`joinsBounded_of`): since the entry word last opened (to `0`, by the landing of the opening's store,
`entry_moves`) every change of it is a worker's join, so it counts joins; in that time the generation moved at most
once (`GenSite.once`), so each worker joined at most four times (two on each side of the move), and the entry word is
at most `4 (T - 1) < 2^63 - 1`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (in_lt wordOf_tr)
open ProverAsm.Threads.Lift (StepAt At IS)

/-! ## The generation -/

/-- The generation's bytes: the pool's word at offset `0`. -/
def GenByte (p q : BitVec 64) : Prop := InRange p 8 q

/-- The bytes a worker's loop keeps between its accesses: the two words and the generation. -/
def FG (p q : BitVec 64) : Prop := WordByte p q ∨ GenByte p q

/-- The bytes a worker's loop keeps between its accesses, with the words (`XB`: `CURRENT` and the count). -/
def FGX (p cura cv q : BitVec 64) : Prop := FG p q ∨ XB cura cv q

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- The generation moves at `s`, in memory. -/
def GenMoves (r : Run (arch lib Call Spawn)) (p : BitVec 64) (s : Nat) : Prop :=
  (wordsAt (r.s (s + 1)).mem p).gen ≠ (wordsAt (r.s s).mem p).gen

/-- **The sites' premise on the generation and the entry word** (OPEN, the sites' obligation):
- `once`: between two moves of the generation the entry word was closed: only thread 0 moves it, by the bump of an
  opening, after the opening's `0` landed on the entry word and before its close;
- `entry0`: thread 0's own steps change the entry word only to a closed one (its close; the opening's store of `0`
  is buffered and lands by a flush);
- `start`: an entry word open at the start is `0`. -/
structure GenSite (r : Run (arch lib Call Spawn)) (p : BitVec 64) : Prop where
  once : ∀ s s', s < s' → GenMoves r p s → GenMoves r p s' →
    ∃ c, s < c ∧ c ≤ s' ∧ Closed (wordsAt (r.s c).mem p).entry
  entry0 : ∀ s, r.who s = 0 → Step (arch lib Call Spawn) 0 (r.s s) (r.s (s + 1)) →
    (wordsAt (r.s (s + 1)).mem p).entry ≠ (wordsAt (r.s s).mem p).entry → Closed (wordsAt (r.s (s + 1)).mem p).entry
  start : ¬ Closed (wordsAt (r.s 0).mem p).entry → (wordsAt (r.s 0).mem p).entry = 0

/-- **The parking path keeps R13** (OPEN until part 6's `park_back_r13` lands): worker `i`, parking at `n₀` (69)
where PoolOff's `ParkAt` holds (the loop's RSP `sp` and the pool in R14, `WRegs` with the loop's `cura` and `q56`,
the word at `sp + 64` R13: `parkAt_of`), until it is back at 55, 66 or 195, and while it meets no stop entry, buffers
no store to the generation, and back there R13 is as at the parking; back at the entry word's load (195), R12 is a
generation value it read on the way (on its view at some `l`) and differs from R13. Below the horizon `N`. The
words hold at the parking (`XAt`, `CURRENT` holding `cv`). -/
def ParkBack (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (T i N : Nat) : Prop :=
  ∀ n₀ t₀, (r.s n₀).thr i = some t₀ → WReg k sp p 69 t₀.st →
    WRegs sp cura q56 t₀.st ((r.s n₀).view (arch lib Call Spawn) i) →
    W64 sp t₀.st ((r.s n₀).view (arch lib Call Spawn) i) → XAt r i cura cv n₀ →
    ∀ m, n₀ ≤ m → (∀ m' ≤ m, PoolAt r p T m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → NoStopBefore r T (m + 1) → m < N →
      (IS r i m → ∀ e ∈ ((r.s (m + 1)).buf i).flatten, e ∈ ((r.s m).buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ GenByte p y.1) ∧
      (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ reg t.st.data .r13 = reg t₀.st.data .r13 ∧
        (t.st.pc = Host.addrOf (k + 195) → reg t.st.data .r12 ≠ reg t.st.data .r13 ∧
          ∃ l, n₀ ≤ l ∧ l ≤ m ∧
            reg t.st.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) p 8)))

/-- **With no store to the generation buffered, a thread reads the generation in memory.** -/
theorem gen_view {S : Sys MachineState DataMem Ent G} {i : Nat} {p : BitVec 64}
    (hb : ∀ e ∈ (S.buf i).flatten, ∀ y ∈ e.bytes, ¬ GenByte p y.1) :
    wordOf (S.view (arch lib Call Spawn) i) p 8 = (wordsAt S.mem p).gen := by
  show wordOf (List.foldl Ent.apply S.mem (S.buf i).flatten) p 8 = wordOf S.mem p 8
  refine wordOf_tr fun n hn ↦ Lift.get_apply_nmem _ _ _ fun hm ↦ ?_
  obtain ⟨x, hx, hxq⟩ := List.mem_map.1 hm
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
  exact hb e he x hxe (hxq ▸ in_lt hn (by decide))

end

/-! ## The loop's segments with their registers -/

/-- **A cut of the worker's loop with its registers**, `g` the generation value: R13 is `g` if `f`; at the entry word's
load and at the join (only when not `f`) R12 is `g` and differs from R13; the loop's fixed registers and frame words
kept (`WRegs`), in the spin (63, 69) the word at `sp + 64` R13. -/
def JCut [Host] (k : Nat) (sp p cura q56 g : BitVec 64) (f : Bool) (st : MachineState) : Prop :=
  (f = true → reg st.data .r13 = g) ∧ WRegs sp cura q56 st st.data.dmem ∧
    ((WAt k sp p 63 st ∧ W64 sp st st.data.dmem) ∨ WAt k sp p 191 st ∨ WAt k sp p 207 st ∨
      (WAt k sp p 69 st ∧ W64 sp st st.data.dmem) ∨
      (f = false ∧ WAt k sp p 195 st ∧ reg st.data .r12 = g ∧ reg st.data .r12 ≠ reg st.data .r13) ∨
      (f = false ∧ AtJoin k sp p st ∧ reg st.data .r12 = g ∧ reg st.data .r12 ≠ reg st.data .r13))

/-- `drain`'s entry from the loop, the fixed registers and frame words kept, R12 `g` if `d`. -/
def DrainR [Host] (k : Nat) (sp p cura q56 g : BitVec 64) (d : Bool) (st : MachineState) : Prop :=
  AtDrain k sp p st ∧ WRegs sp cura q56 st st.data.dmem ∧ (d = true → reg st.data .r12 = g)

section
open NativeRustcX64.Sym
variable [Host]

/-- A walk's condition that two registers differ, false: they differ. -/
theorem cmp_false {sp : BitVec 64} {u : MachineData} {ret : BitVec 64} {a b : Reg64}
    (h : (SBool.cmp .eq .W64 (.reg a) (.reg b)).eval (envW sp u ret) = false) :
    NativeRustcX64.reg u a ≠ NativeRustcX64.reg u b := by
  simp [SBool.eval, Sym.eval, CmpOp.apply] at h
  show u.regs.get64 a ≠ u.regs.get64 b
  by_cases hab : u.regs.get64 a = u.regs.get64 b <;> simp_all

/-- A walk's condition that two registers are not equal, true: they differ. -/
theorem cmpNot_true {sp : BitVec 64} {u : MachineData} {ret : BitVec 64} {a b : Reg64}
    (h : (SBool.cmp .eq .W64 (.reg a) (.reg b)).not.eval (envW sp u ret) = true) :
    NativeRustcX64.reg u a ≠ NativeRustcX64.reg u b := by
  simp [SBool.eval, Sym.eval, CmpOp.apply] at h
  show u.regs.get64 a ≠ u.regs.get64 b
  by_cases hab : u.regs.get64 a = u.regs.get64 b <;> simp_all

/-- The walk's ZF condition, read off the start state. -/
theorem zf_eval {sp : BitVec 64} {u : MachineData} {ret : BitVec 64} {v : Bool}
    (h : SBool.flagZF.not.eval (envW sp u ret) = v) : u.status.zf = !v := by
  cases v <;> simpa [SBool.eval, envW, Env.ofMachine] using h

end

section
variable [Host] {k : Nat} {sp p cura q56 g : BitVec 64}

/-- A cut at 63, 191, 207 or 69, R13 kept. -/
theorem cut_keep {f : Bool} {u st : MachineState} (h13 : f = true → reg u.data .r13 = g)
    (e13 : reg st.data .r13 = reg u.data .r13) (hR : WRegs sp cura q56 st st.data.dmem)
    (h : (WAt k sp p 63 st ∧ W64 sp st st.data.dmem) ∨ WAt k sp p 191 st ∨ WAt k sp p 207 st ∨
      (WAt k sp p 69 st ∧ W64 sp st st.data.dmem)) : JCut k sp p cura q56 g f st :=
  ⟨fun hf ↦ e13.trans (h13 hf), hR, by rcases h with h | h | h | h <;> simp only [h, true_or, or_true, true_and]⟩

/-- The entry word's load reached with R12 `g` unlike R13: only when not `f`. -/
theorem cut_195 {f : Bool} {u st : MachineState} (hw : WAt k sp p 195 st) (hR : WRegs sp cura q56 st st.data.dmem)
    (h12 : reg u.data .r12 = g)
    (h13 : f = true → reg u.data .r13 = g) (e12 : reg st.data .r12 = reg u.data .r12)
    (e13 : reg st.data .r13 = reg u.data .r13) (hne : reg u.data .r12 ≠ reg u.data .r13) :
    JCut k sp p cura q56 g f st := by
  cases f
  · exact ⟨fun h ↦ absurd h (by decide), hR, .inr (.inr (.inr (.inr (.inl ⟨rfl, hw, e12.trans h12, by
      rw [e12, e13]; exact hne⟩))))⟩
  · exact absurd (h12.trans (h13 rfl).symm) hne

/-- The join reached with R12 `g` unlike R13. -/
theorem cut_join {u st : MachineState} (hw : AtJoin k sp p st) (hR : WRegs sp cura q56 st st.data.dmem)
    (h12 : reg u.data .r12 = g)
    (e12 : reg st.data .r12 = reg u.data .r12) (e13 : reg st.data .r13 = reg u.data .r13)
    (hne : reg u.data .r12 ≠ reg u.data .r13) : JCut k sp p cura q56 g false st :=
  ⟨fun h ↦ absurd h (by decide), hR, .inr (.inr (.inr (.inr (.inr ⟨rfl, hw, e12.trans h12, by
    rw [e12, e13]; exact hne⟩))))⟩

variable (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- From the spin's head (55): to the generation's load, R13 kept. -/
theorem cutJ55 {f : Bool} {u : MachineState} (hu : WAt k sp p 55 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h13 : f = true → reg u.data .r13 = g) : Eventually (WAcc sp) (JCut k sp p cura q56 g f) u :=
  wwalkR (ret := 0) hp hnw spin55 hu hr ⟨trivial, trivial⟩ ⟨by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ (cut_keep h13 (hs.regs .r13 _ rfl) hr'
      (.inl ⟨leaf_wat hnw hu hs rfl rfl hq, leaf_w64s hs (by decide +kernel)⟩)), trivial⟩

/-- After the load at 63, R12 `g`: to 195 (R12 unlike R13), 63 or 69. -/
theorem cutJ64 {f : Bool} {u : MachineState} (hu : WAt k sp p 64 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h64 : W64 sp u u.data.dmem) (h12 : reg u.data .r12 = g)
    (h13 : f = true → reg u.data .r13 = g) : Eventually (WAcc sp) (JCut k sp p cura q56 g f) u :=
  wwalkR (ret := 0) hp hnw spin64 hu hr ⟨trivial, trivial, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ (cut_195 (leaf_wat hnw hu hs rfl rfl hq) hr' h12 h13 (hs.regs .r12 _ rfl)
        (hs.regs .r13 _ rfl) (cmpNot_true hc.1)),
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ (cut_keep h13 (hs.regs .r13 _ rfl) hr'
        (.inl ⟨leaf_wat hnw hu hs rfl rfl hq, leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩)),
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ (cut_keep h13 (hs.regs .r13 _ rfl) hr'
        (.inr (.inr (.inr ⟨leaf_wat hnw hu hs rfl rfl hq, leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩)))),
      trivial⟩

/-- From the spin's count check (66): to 63 or 69, R13 kept. -/
theorem cutJ66 {f : Bool} {u : MachineState} (hu : WAt k sp p 66 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h64 : W64 sp u u.data.dmem) (h13 : f = true → reg u.data .r13 = g) :
    Eventually (WAcc sp) (JCut k sp p cura q56 g f) u :=
  wwalkR (ret := 0) hp hnw spin66 hu hr ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ (cut_keep h13 (hs.regs .r13 _ rfl) hr'
        (.inl ⟨leaf_wat hnw hu hs rfl rfl hq, leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩)),
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ (cut_keep h13 (hs.regs .r13 _ rfl) hr'
        (.inr (.inr (.inr ⟨leaf_wat hnw hu hs rfl rfl hq, leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩)))),
      trivial⟩

/-- After the load at 191, R12 `g`: to the spin's head or to 195 (R12 unlike R13). -/
theorem cutJ192 {f : Bool} {u : MachineState} (hu : WAt k sp p 192 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h12 : reg u.data .r12 = g)
    (h13 : f = true → reg u.data .r13 = g) : Eventually (WAcc sp) (JCut k sp p cura q56 g f) u :=
  wwalkR (ret := 0) hp hnw seen192 hu hr ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ cutJ55 hp hnw (leaf_wat hnw hu hs rfl rfl hq) hr'
        fun hf ↦ (hs.regs .r13 _ rfl).trans (h13 hf),
      fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ (cut_195 (leaf_wat hnw hu hs rfl rfl hq) hr' h12 h13 (hs.regs .r12 _ rfl)
        (hs.regs .r13 _ rfl) (cmp_false hc.1)), trivial⟩

/-- After the entry word's load, R12 `g` unlike R13: to 191, or to the join. -/
theorem cutJ196 {u : MachineState} (hu : WAt k sp p 196 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h12 : reg u.data .r12 = g)
    (hne : reg u.data .r12 ≠ reg u.data .r13) : Eventually (WAcc sp) (JCut k sp p cura q56 g false) u :=
  wwalkR (ret := 0) hp hnw try196 hu hr ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨fun h ↦ absurd h (by decide), hr',
        .inr (.inl (leaf_wat hnw hu hs rfl rfl hq))⟩,
      fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ (cut_join (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq) hr' h12
        (hs.regs .r12 _ rfl) (hs.regs .r13 _ rfl) hne), trivial⟩

/-- After a failed join (ZF clear), R12 `g` unlike R13: to 191 or to the join again. -/
theorem cutJ202 {u : MachineState} (hu : WAt k sp p 202 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (hz : u.data.status.zf = false)
    (h12 : reg u.data .r12 = g) (hne : reg u.data .r12 ≠ reg u.data .r13) :
    Eventually (WAcc sp) (JCut k sp p cura q56 g false) u :=
  wwalkR (ret := (Host.addrOf (k + 205)).toBitVec) hp hnw after202 hu hr ⟨trivial, trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨fun h ↦ absurd h (by decide), hr',
        .inr (.inl (leaf_wat hnw hu hs rfl rfl hq))⟩,
      fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ (cut_join (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq) hr' h12
        (hs.regs .r12 _ rfl) (hs.regs .r13 _ rfl) hne),
      fun _ ⟨_, hc, _⟩ _ ↦ absurd ((zf_eval hc.1).symm.trans hz) (by decide), trivial⟩

/-- After a successful join (ZF set): into `drain`, R12 kept. -/
theorem intoJ202 {u : MachineState} (hu : WAt k sp p 202 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (hz : u.data.status.zf = true) :
    Eventually (WAcc sp) (fun st ↦ AtDrain k sp p st ∧ WRegs sp cura q56 st st.data.dmem ∧
      reg st.data .r12 = reg u.data .r12) u :=
  wwalkR (ret := (Host.addrOf (k + 205)).toBitVec) hp hnw after202 hu hr ⟨trivial, trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ _ ↦ absurd ((zf_eval hc.2.1).symm.trans hz) (by decide),
      fun _ ⟨_, hc, _⟩ _ ↦ absurd ((zf_eval hc.2.1).symm.trans hz) (by decide),
      fun st ⟨hs, _, hq1, hq2⟩ hr' ↦ .done _ ⟨⟨hq1, hq2, by
        refine (hs.regs .rsp _ rfl).trans ?_
        show sp - 8#64 + BitVec.ofInt 64 0 = sp - 8#64
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], (hs.regs .rdi _ rfl).trans hu.r14,
        (hs.regs .r14 _ rfl).trans hu.r14,
        fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw _).toWFRo _ (hu.mapped n hn)⟩, hr', hs.regs .r12 _ rfl⟩,
      trivial⟩

/-- After the exit: to the load at 207, R13 taking R12. -/
theorem cutJ206 {f : Bool} {u : MachineState} (hu : WAt k sp p 206 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h12 : f = true → reg u.data .r12 = g) : Eventually (WAcc sp) (JCut k sp p cura q56 g f) u :=
  wwalkR (ret := 0) hp hnw back206 hu hr ⟨trivial, trivial⟩ ⟨by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨fun hf ↦ (hs.regs .r13 _ rfl).trans (h12 hf), hr',
      .inr (.inr (.inl (leaf_wat hnw hu hs rfl rfl hq)))⟩, trivial⟩

/-- After the load at 207, R12 `g`: to the spin's head or to 195 (R12 unlike R13). -/
theorem cutJ208 {f : Bool} {u : MachineState} (hu : WAt k sp p 208 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h12 : reg u.data .r12 = g)
    (h13 : f = true → reg u.data .r13 = g) : Eventually (WAcc sp) (JCut k sp p cura q56 g f) u :=
  wwalkR (ret := 0) hp hnw seen208 hu hr ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ cutJ55 hp hnw (leaf_wat hnw hu hs rfl rfl hq) hr'
        fun hf ↦ (hs.regs .r13 _ rfl).trans (h13 hf),
      fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ (cut_195 (leaf_wat hnw hu hs rfl rfl hq) hr' h12 h13 (hs.regs .r12 _ rfl)
        (hs.regs .r13 _ rfl) (cmp_false hc.1)), trivial⟩

end


/-! ## The loads with their registers -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The generation's loads of the loop with their registers** (63, 191, 207): a step within equality on the view
to the next place, memory as it was, R12 the generation on the view, R13 kept. -/
theorem genJ_at {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) {sp p : BitVec 64} (hnw : NoWrap p poolBytes)
    {tb : BitVec 64} {F : BitVec 64 → Prop} {j : Nat} (hj : j ∈ [63, 191, 207]) {st : MachineState}
    {d : DataMem} (hw : WReg k sp p j st) (hmG : Mapped d (p + BitVec.ofNat 64 0) 8) :
    StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) (view st d)
      (fun st' ↦ WReg k sp p (j + 1) st' ∧ st'.data.dmem = d ∧ reg st'.data .r13 = reg st.data .r13 ∧
        reg st'.data .r12 = BitVec.ofNat 64 (wordOf d (p + BitVec.ofNat 64 0) 8) ∧ st'.data.df = st.data.df ∧
        reg st'.data .rbx = reg st.data .rbx ∧ reg st'.data .rbp = reg st.data .rbp) := by
  have hpc : view st d = ⟨(view st d).data, Host.addrOf (k + j)⟩ := by
    show (⟨_, st.pc⟩ : MachineState) = _; rw [hw.1]; rfl
  have hb : reg (view st d).data .r14 = p := hw.2.2
  have post : ∀ st' : MachineState,
      st'.pc = Host.addrOf (k + j + 1) ∧ st'.data.dmem = (view st d).data.dmem ∧ st'.data.df = (view st d).data.df ∧
        reg st'.data .r12 = BitVec.ofNat 64 (wordOf (view st d).data.dmem (p + BitVec.ofNat 64 0) 8) ∧
        (∀ r, r ≠ .r12 → reg st'.data r = reg (view st d).data r) →
      WReg k sp p (j + 1) st' ∧ st'.data.dmem = d ∧ reg st'.data .r13 = reg st.data .r13 ∧
        reg st'.data .r12 = BitVec.ofNat 64 (wordOf d (p + BitVec.ofNat 64 0) 8) ∧ st'.data.df = st.data.df ∧
        reg st'.data .rbx = reg st.data .rbx ∧ reg st'.data .rbp = reg st.data .rbp :=
    fun st' ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, (h5 .rsp (by decide)).trans hw.2.1, (h5 .r14 (by decide)).trans hw.2.2⟩,
      h2, h5 .r13 (by decide), h4, h3, h5 .rbx (by decide), h5 .rbp (by decide)⟩
  have hl : ∀ {S' : Sym.SState}, DrainWalk.oneStep Closure0Closure1Closure12.code j (tWordRo 0) S' = true →
      ¬ lib (view st d).pc := fun h hl ↦ by
    rw [hpc] at hl
    exact hlib _ k j hp (DrainWalk.oneStep_lt h) hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · refine load_stepAt (hl ok63R) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok63R hb hnw hmG) fun _ h ↦ h.2.1
    rw [hpc]; exact Kraken.Effects.AllAcc.post post (gen63 hp hb hnw hmG)
  · refine load_stepAt (hl ok191R) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok191R hb hnw hmG)
      fun _ h ↦ h.2.1
    rw [hpc]; exact Kraken.Effects.AllAcc.post post (gen191 hp hb hnw hmG)
  · refine load_stepAt (hl ok207R) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok207R hb hnw hmG)
      fun _ h ↦ h.2.1
    rw [hpc]; exact Kraken.Effects.AllAcc.post post (gen207 hp hb hnw hmG)

/-- **The entry word's load with the registers** (195): R12 and R13 kept. -/
theorem entryJ_at {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) {sp p : BitVec 64} (hnw : NoWrap p poolBytes)
    {tb : BitVec 64} {F : BitVec 64 → Prop} {st : MachineState}
    {d : DataMem} (hw : WReg k sp p 195 st) (hmE : Mapped d (p + BitVec.ofNat 64 256) 8) :
    StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) (view st d)
      (fun st' ↦ WReg k sp p 196 st' ∧ st'.data.dmem = d ∧ reg st'.data .r13 = reg st.data .r13 ∧
        reg st'.data .r12 = reg st.data .r12 ∧ st'.data.df = st.data.df ∧
        reg st'.data .rbx = reg st.data .rbx ∧ reg st'.data .rbp = reg st.data .rbp) := by
  have hpc : view st d = ⟨(view st d).data, Host.addrOf (k + 195)⟩ := by
    show (⟨_, st.pc⟩ : MachineState) = _; rw [hw.1]; rfl
  have hb : reg (view st d).data .r14 = p := hw.2.2
  have hl : ¬ lib (view st d).pc := fun hl ↦ by
    rw [hpc] at hl
    exact hlib _ k 195 hp (DrainWalk.oneStep_lt ok195R) hl
  refine load_stepAt hl ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok195R hb hnw hmE) fun _ h ↦ h.2.1
  rw [hpc]
  exact Kraken.Effects.AllAcc.post (fun st' ⟨h1, h2, h3, _, h5⟩ ↦
    ⟨⟨h1, (h5 .rsp (by decide)).trans hw.2.1, (h5 .r14 (by decide)).trans hw.2.2⟩, h2, h5 .r13 (by decide),
      h5 .r12 (by decide), h3, h5 .rbx (by decide), h5 .rbp (by decide)⟩) (entry195 hp hb hnw hmE)

/-! ## The worker's place after a join, with its registers -/

/-- The rank of a place of the loop between the words: `3` once R13 is the generation value, else `1`. -/
def jrank : Bool → Nat
  | true => 3
  | false => 1

/-- The rank of a place between a join and its exit: `2` once R12 is the generation value, else `0`. -/
def drank : Bool → Nat
  | true => 2
  | false => 0

/-- **Where worker `i` stands at `m`, after its join at `a`, with its registers**, `g` the generation value, ranked:
`0` on the way from the join at `a` to its exit, `1` in the loop (where it may join), `2` on the way from a join on
R12 = `g` to its exit, `3` in the loop with R13 = `g` or after a stop entry. As `WPos`, each place is ready for the
next step:
- `free`: in a segment of the loop (`f`: R13 is `g`), keeping the words and the generation on its way to a `JCut`,
  with no store to the generation buffered;
- `load`: at a load of the generation, with no store to the generation buffered;
- `entry`, `join`: at the entry word's load or at the join, R12 `g` unlike R13 (rank `1` only);
- `into`, `drain`, `ret`: as `WPos`'s, joined, R12 `g` if `d`;
- `stop`: at or after a stop entry;
- `off`: on the parking path since `n₀ > a` (R13 `g` there if `f`), not back yet, with no store to the generation
  buffered since.
Out of the parking path the words hold (`XAt`, `CURRENT` holding `cv`), and at the parking they held; a segment
keeps them too (`FGX`). -/
inductive JPos (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv g : BitVec 64) (i a m : Nat) : Nat → Prop
  | free (f : Bool) (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s →
      StepAt lib Call Spawn t.tb (FGX p cura cv) (RW sp) (fun _ ↦ True) s mid →
      (∀ s', mid s' → Eventually (StepAt lib Call Spawn t.tb (FGX p cura cv) (RW sp) (fun _ ↦ True))
        (JCut k sp p cura q56 g f) s') →
      BufIn r i m (fun q ↦ ¬ GenByte p q) → XAt r i cura cv m → JPos k r p sp cura q56 cv g i a m (jrank f)
  | load (f : Bool) (t : Thr MachineState) (j : Nat) :
      (r.s m).thr i = some t → t.mode = .run → j ∈ [63, 191, 207] → WReg k sp p j t.st →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) →
      (j = 63 → W64 sp t.st ((r.s m).view (arch lib Call Spawn) i)) →
      (f = true → reg t.st.data .r13 = g) → BufIn r i m (fun q ↦ ¬ GenByte p q) → XAt r i cura cv m →
      JPos k r p sp cura q56 cv g i a m (jrank f)
  | entry (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 195 t.st →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) → reg t.st.data .r12 = g →
      reg t.st.data .r12 ≠ reg t.st.data .r13 → BufIn r i m (fun q ↦ ¬ GenByte p q) → XAt r i cura cv m →
      JPos k r p sp cura q56 cv g i a m 1
  | join (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 201 t.st →
      (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1 →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) → reg t.st.data .r12 = g →
      reg t.st.data .r12 ≠ reg t.st.data .r13 → XAt r i cura cv m → JPos k r p sp cura q56 cv g i a m 1
  | into (d : Bool) (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s →
      StepAt lib Call Spawn t.tb (fun q ↦ ¬ InRange (wframe sp) 80 q) (RW sp) (fun _ ↦ True) s mid →
      (∀ s', mid s' → Eventually (StepAt lib Call Spawn t.tb (fun q ↦ ¬ InRange (wframe sp) 80 q) (RW sp)
        (fun _ ↦ True)) (DrainR k sp p cura q56 g d) s') →
      BufIn r i m (InRange (wframe sp) 80) → JoinedH r p i m → XAt r i cura cv m →
      JPos k r p sp cura q56 cv g i a m (drank d)
  | drain (d : Bool) (n : Nat) (t₀ : Thr MachineState) :
      n ≤ m → (r.s n).thr i = some t₀ → t₀.mode = .run →
      AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)) → Arr r i n →
      (d = true → reg t₀.st.data .r12 = g) →
      JoinedH r p i n → BufIn r i n (InRange (wframe sp) 80) → Lift.Quiet r i (WordByte p) n m →
      (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') →
      WRegs sp cura q56 t₀.st ((r.s n).view (arch lib Call Spawn) i) →
      FWords sp cura q56 ((r.s m).view (arch lib Call Spawn) i) → XAt r i cura cv m →
      JPos k r p sp cura q56 cv g i a m (drank d)
  | ret (d : Bool) (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 205 t.st →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) → JoinedH r p i m →
      (d = true → reg t.st.data .r12 = g) → XAt r i cura cv m → JPos k r p sp cura q56 cv g i a m (drank d)
  | stop (n₀ : Nat) : n₀ ≤ m → StopAt r i n₀ → JPos k r p sp cura q56 cv g i a m 3
  | off (f : Bool) (n₀ : Nat) (t₀ : Thr MachineState) :
      a < n₀ → n₀ ≤ m → (r.s n₀).thr i = some t₀ → WReg k sp p 69 t₀.st →
      WRegs sp cura q56 t₀.st ((r.s n₀).view (arch lib Call Spawn) i) →
      W64 sp t₀.st ((r.s n₀).view (arch lib Call Spawn) i) →
      (f = true → reg t₀.st.data .r13 = g) → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      (∀ l, n₀ ≤ l → l ≤ m → BufIn r i l (fun q ↦ ¬ GenByte p q)) → XAt r i cura cv n₀ →
      JPos k r p sp cura q56 cv g i a m (jrank f)

omit [Host] in
/-- The generation is apart from the worker's frame, when the frame and the pool are. -/
theorem gen_not_wframe {sp p : BitVec 64} (ha : Apart (wframe sp) 80 p poolBytes) (hp : NoWrap p poolBytes)
    (hw : NoWrap (wframe sp) 80) {q : BitVec 64} (h : GenByte p q) : ¬ InRange (wframe sp) 80 q := by
  unfold Apart NoWrap poolBytes at *
  unfold GenByte InRange at *
  bv_omega

section
variable {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv g : BitVec 64} {T i a : Nat}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
  (hnw : NoWrap p poolBytes) {N : Nat} (W : WorkerHyp k r p sp cura q56 cv T i N)

include hlib hnw W in
/-- A run of the loop's frame is a run within `RW` keeping the words, the generation and `CURRENT` and the count. -/
theorem wsegG {tb : BitVec 64} {Q : MachineState → Prop} {s : MachineState} (h : Eventually (WAcc sp) Q s) :
    Eventually (StepAt lib Call Spawn tb (FGX p cura cv) (RW sp) (fun _ ↦ True)) Q s :=
  wseg hlib (fun _ hq ↦ hq.elim (fun h ↦ h.elim (words_not_wframe W.apart hnw W.nwF) (gen_not_wframe W.apart hnw W.nwF))
    fun h ↦ (W.xF _ h).1) h

/-- No store to the generation buffered, kept by a step that keeps the words and the generation. -/
theorem bufG_next {F : BitVec 64 → Prop} (hF : ∀ q, FG p q → F q) {m : Nat}
    (hb : BufIn r i m (fun q ↦ ¬ GenByte p q))
    (hq : IS r i m → Lift.QuietAt r i F m) : BufIn r i (m + 1) (fun q ↦ ¬ GenByte p q) :=
  bufIn_next hb fun hIS e he ↦ ((hq hIS).2 e he).imp id fun h y hy hg ↦ h y hy (hF _ (.inr hg))

theorem quietW {F : BitVec 64 → Prop} (hF : ∀ q, FG p q → F q) {m : Nat} (hq : Lift.QuietAt r i F m) :
    Lift.QuietAt r i (WordByte p) m :=
  DrainWalk.quietAt_anti r i (fun _ hq ↦ hF _ (.inl hq)) hq

include W in
/-- A step quiet on the words is no join. -/
theorem not_joins {m : Nat} (hq : IS r i m → Lift.QuietAt r i (WordByte p) m) : ¬ JoinsAt r p i m :=
  fun ⟨hIS, hne⟩ ↦ hne (wordsSame_of_quietAt hIS.2 (hq hIS) (W.lw (m + 1))).1

/-- A generation load with no store to the generation buffered reads the generation in memory. -/
theorem read_gen {m : Nat} (hb : BufIn r i m (fun q ↦ ¬ GenByte p q))
    (hG : BitVec.ofNat 64 (wordsAt (r.s m).mem p).gen = g) :
    BitVec.ofNat 64 (wordOf ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 0) 8) = g := by
  rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p, gen_view hb]; exact hG

/-- **Ready from a segment to a cut.** -/
theorem ready_cut {m : Nat} (ham : a < m) {f : Bool} {t : Thr MachineState} {s : MachineState}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (he : Eventually (StepAt lib Call Spawn t.tb (FGX p cura cv) (RW sp) (fun _ ↦ True)) (JCut k sp p cura q56 g f) s)
    (hb : BufIn r i m (fun q ↦ ¬ GenByte p q)) (hx : XAt r i cura cv m) :
    JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a m (jrank f) := by
  cases he with
  | step _ mid hs hrest => exact .free f t s mid ht hr hat hs hrest hb hx
  | done _ hQ =>
    obtain ⟨-, hrg, -⟩ := at_regs hat
    have e12 : reg t.st.data .r12 = reg s.data .r12 := by show t.st.data.regs.get64 .r12 = _; rw [hrg]
    have e13 : reg t.st.data .r13 = reg s.data .r13 := by show t.st.data.regs.get64 .r13 = _; rw [hrg]
    have hR' := wregs_of_at hat hQ.2.1
    obtain ⟨h13, -, ⟨h, h64⟩ | h | h | ⟨h, h64⟩ | ⟨rfl, h, h12, hne⟩ | ⟨rfl, h, h12, hne⟩⟩ := hQ
    · exact .load f t 63 ht hr (by decide) (wreg_of_wat hat h) hR' (fun _ ↦ w64_of_at hat h64)
        (fun hf ↦ e13.trans (h13 hf)) hb hx
    · exact .load f t 191 ht hr (by decide) (wreg_of_wat hat h) hR' (fun h ↦ absurd h (by decide))
        (fun hf ↦ e13.trans (h13 hf)) hb hx
    · exact .load f t 207 ht hr (by decide) (wreg_of_wat hat h) hR' (fun h ↦ absurd h (by decide))
        (fun hf ↦ e13.trans (h13 hf)) hb hx
    · exact .off f m t ham (Nat.le_refl _) ht (wreg_of_wat hat h) hR' (w64_of_at hat h64)
        (fun hf ↦ e13.trans (h13 hf))
        (fun _ h1 h2 ↦ absurd h2 (by omega)) (fun l h1 h2 ↦ by rw [show l = m by omega]; exact hb) hx
    · exact .entry t ht hr (wreg_of_wat hat h) hR' (e12.trans h12) (by rw [e12, e13]; exact hne) hb hx
    · refine .join t ht hr (wreg_of_wat hat h.1) ?_ hR' (e12.trans h12) (by rw [e12, e13]; exact hne) hx
      show (t.st.data.regs.get64 .rcx).toNat = (t.st.data.regs.get64 .rax).toNat + 1
      rw [hrg]; exact h.2.1

include hlib hnw W in
/-- **Ready from the loop's place `j`** on the worker's own state, by a walk of the loop's frame to a cut. -/
theorem ready_w {m : Nat} (ham : a < m) {f : Bool} {t : Thr MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) {j : Nat} (hw : WReg k sp p j t.st)
    (he : WAt k sp p j (view t.st ((r.s m).view (arch lib Call Spawn) i)) →
      Eventually (WAcc sp) (JCut k sp p cura q56 g f) (view t.st ((r.s m).view (arch lib Call Spawn) i)))
    (hb : BufIn r i m (fun q ↦ ¬ GenByte p q)) (hx : XAt r i cura cv m) :
    JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a m (jrank f) :=
  ready_cut (s := view t.st ((r.s m).view (arch lib Call Spawn) i)) ham ht hr ⟨rfl, rw_refl _⟩
    (wsegG hlib hnw W (he (wat_of_wreg hw (W.mapF m)))) hb hx

/-- **Ready in `drain`**: ended at `m` (back at the exit, R12 and the fixed registers kept, or at a stop entry), or
still in it. -/
theorem ready_drainJ (hlw : WordsOff r p i) {m n : Nat} {d : Bool} {t₀ : Thr MachineState} (hnm : n ≤ m)
    (ht₀ : (r.s n).thr i = some t₀) (hr₀ : t₀.mode = .run)
    (hd : AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)))
    (har : Arr r i n) (h12 : d = true → reg t₀.st.data .r12 = g) (hjn : JoinedH r p i n)
    (hbn : BufIn r i n (InRange (wframe sp) 80)) (hq : Lift.Quiet r i (WordByte p) n m)
    (hne : ∀ n', n ≤ n' → n' < m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n')
    (hR₀ : WRegs sp cura q56 t₀.st ((r.s n).view (arch lib Call Spawn) i))
    (hW : FWords sp cura q56 ((r.s m).view (arch lib Call Spawn) i)) (hx : XAt r i cura cv m) :
    ∃ ph, JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a m ph ∧ drank d ≤ ph := by
  by_cases hE : Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop m
  · obtain ⟨t, ht, hr, ⟨hpc, hrsp, hcs, hdf⟩ | hst⟩ := hE
    · have hJ := joinedH_stays hlw hjn (m - n) (by rwa [Nat.add_sub_cancel' hnm])
      rw [Nat.add_sub_cancel' hnm] at hJ
      refine ⟨_, .ret d t ht hr ⟨hpc.trans hd.2.1, ?_, (hcs .r14 rfl).trans hd.2.2.2.2.1⟩
        ⟨(hcs .rbx rfl).trans hR₀.1, (hcs .rbp rfl).trans hR₀.2.1, hdf, hW.1, hW.2⟩ hJ
        (fun hd' ↦ (hcs .r12 rfl).trans (h12 hd')) hx, Nat.le_refl _⟩
      rw [hrsp, hd.2.2.1, BitVec.sub_add_cancel]
    · exact ⟨_, .stop m (Nat.le_refl _) ⟨t, ht, hst⟩, by cases d <;> decide⟩
  · exact ⟨_, .drain d n t₀ hnm ht₀ hr₀ hd har h12 hjn hbn hq (fun n' h1 h2 ↦ by
      rcases Nat.lt_or_ge n' m with h | h
      · exact hne n' h1 h
      · rw [show n' = m by omega]; exact hE) hR₀ hW hx, Nat.le_refl _⟩

include W in
/-- **Ready on the way into `drain`**, joined. -/
theorem ready_intoJ {m : Nat} {d : Bool} {t : Thr MachineState} {s : MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (he : Eventually (StepAt lib Call Spawn t.tb (fun q ↦ ¬ InRange (wframe sp) 80 q) (RW sp) (fun _ ↦ True))
      (DrainR k sp p cura q56 g d) s) (hb : BufIn r i m (InRange (wframe sp) 80)) (hj : JoinedH r p i m)
    (hx : XAt r i cura cv m) (har : Arr r i m) :
    ∃ ph, JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a m ph ∧ drank d ≤ ph := by
  cases he with
  | step _ mid hs hrest => exact ⟨_, .into d t s mid ht hr hat hs hrest hb hj hx, Nat.le_refl _⟩
  | done _ hQ =>
    obtain ⟨-, hrg, -⟩ := at_regs hat
    have hR := wregs_of_at hat hQ.2.1
    exact ready_drainJ W.lw (Nat.le_refl _) ht hr (atDrain_of hat hQ.1 (W.mapF m)) har
      (fun hd ↦ by show t.st.data.regs.get64 .r12 = g; rw [hrg]; exact hQ.2.2 hd) hj hb DrainWalk.quiet_nil
      (fun _ h1 h2 ↦ absurd h2 (by omega)) hR ⟨hR.2.2.2.1, hR.2.2.2.2⟩ hx

/-- A load's step within equality on the view leaves the view and keeps `WRegs` and `W64` (R13 kept). -/
theorem regs_load {m : Nat} {t : Thr MachineState} {l : MachineState} {m₁ : MachineData}
    (hat' : At (fun d₁ d₂ ↦ d₂ = d₁) { t with st := l } ((r.s (m + 1)).view (arch lib Call Spawn) i) ⟨m₁, l.pc⟩)
    (hrg : l.data.regs = m₁.regs) (hmem : m₁.dmem = (r.s m).view (arch lib Call Spawn) i)
    (hdf : m₁.df = t.st.data.df) (hbx : reg m₁ .rbx = reg t.st.data .rbx) (hbp : reg m₁ .rbp = reg t.st.data .rbp)
    (h13 : reg m₁ .r13 = reg t.st.data .r13)
    (hR : WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i)) :
    WRegs sp cura q56 l ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
      (W64 sp t.st ((r.s m).view (arch lib Call Spawn) i) → W64 sp l ((r.s (m + 1)).view (arch lib Call Spawn) i)) := by
  have hV' : (r.s (m + 1)).view (arch lib Call Spawn) i = (r.s m).view (arch lib Call Spawn) i := hat'.2.trans hmem
  have hV : RW sp ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
    fun q _ ↦ by rw [hV']
  exact ⟨wregs_move hV ((congrArg (·.get64 .rbx) hrg).trans hbx) ((congrArg (·.get64 .rbp) hrg).trans hbp)
      ((congrArg (·.data.df) hat'.1).trans hdf) hR,
    w64_move hV ((congrArg (·.get64 .r13) hrg).trans h13)⟩

include hsys hsp hp hlib hnw W in
/-- **A worker's step from where it stands after its join at `a`**: it stands somewhere after it, of a rank no lower;
and if the step is a join, the rank was `1` and is at least `2` after it. -/
theorem jpos_step (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8)
    (hi : 1 ≤ i) (hT : i < T) (hpark : ParkBack k r p sp cura q56 cv T i N) {m ph : Nat} (ham : a < m)
    (hpool : ∀ m' ≤ m, PoolAt r p T m') (hns : ∀ n₀ ≤ m, ¬ StopAt r i n₀) (hN : NoStopBefore r T (m + 1))
    (hmN : m < N)
    (hG : ∀ l, a < l → l ≤ m → BitVec.ofNat 64 (wordsAt (r.s l).mem p).gen = g)
    (h : JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a m ph) :
    ∃ ph', JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a (m + 1) ph' ∧ ph ≤ ph' ∧
      (JoinsAt r p i m → ph = 1 ∧ 2 ≤ ph') := by
  have fg : ∀ q, FG p q → FGX p cura cv q := fun _ h ↦ .inl h
  -- the words after the worker's step quiet on `FGX`, or after another's move
  have xq : XAt r i cura cv m → Lift.QuietAt r i (FGX p cura cv) m → XAt r i cura cv (m + 1) :=
    fun hx hq ↦ hx.quiet hq (fun _ h ↦ .inr h) (W.xown (m + 1))
  have xo : XAt r i cura cv m → ¬ IS r i m → XAt r i cura cv (m + 1) := fun hx hIS ↦ hx.keep (W.kx m hN hmN hIS)
  cases h with
  | free f t s mid ht hr hat hs hrest hb hx =>
    by_cases hIS : IS r i m
    · obtain ⟨hq, l, m₁, hl, hm₁, hat', -⟩ := stepAt_run hsys hsp ht hr hat hs hIS
      exact ⟨_, ready_cut (by omega) hl hr hat' (hrest _ hm₁) (bufG_next fg hb fun _ ↦ hq) (xq hx hq),
        Nat.le_refl _, fun hj ↦ absurd hj (not_joins W fun _ ↦ quietW fg hq)⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨_, .free f t s mid ht' hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (W.frame m hN hmN hIS)) hs hrest
        (bufG_next fg hb fun h ↦ absurd h hIS) (xo hx hIS), Nat.le_refl _, fun hj ↦ absurd hj.1 hIS⟩
  | load f t j ht hr hj hw hR h64 h13 hb hx =>
    by_cases hIS : IS r i m
    · have hs := genJ_at (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb) (F := FGX p cura cv) hp hlib hnw
        hj hw (W.mapG m)
      have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
          (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
      obtain ⟨hq, l, m₁, hl, ⟨hw', hmem, h13', h12', hdf, hbx, hbp⟩, hat', hrg⟩ := stepAt_run hsys hsp ht hr hat hs hIS
      have hwl : WReg k sp p (j + 1) l := ⟨hw'.1, by
        show l.data.regs.get64 .rsp = sp; rw [hrg]; exact hw'.2.1, by
        show l.data.regs.get64 .r14 = p; rw [hrg]; exact hw'.2.2⟩
      have e12 : reg l.data .r12 = g := by
        show l.data.regs.get64 .r12 = g; rw [hrg]; exact h12'.trans (read_gen hb (hG m ham (Nat.le_refl _)))
      have e13 : reg l.data .r13 = reg t.st.data .r13 := by
        show l.data.regs.get64 .r13 = _; rw [hrg]; exact h13'
      obtain ⟨hR', h64'⟩ := regs_load hat' hrg hmem hdf hbx hbp h13' hR
      have hb' := bufG_next fg hb fun _ ↦ hq
      refine ⟨_, ready_w hlib hnw W (by omega) hl hr hwl ?_ hb' (xq hx hq), Nat.le_refl _,
        fun hj' ↦ absurd hj' (not_joins W fun _ ↦ quietW fg hq)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact fun hu ↦ cutJ64 hp W.nwF hu hR' (h64' (h64 rfl)) e12 fun hf ↦ e13.trans (h13 hf)
      · exact fun hu ↦ cutJ192 hp W.nwF hu hR' e12 fun hf ↦ e13.trans (h13 hf)
      · exact fun hu ↦ cutJ208 hp W.nwF hu hR' e12 fun hf ↦ e13.trans (h13 hf)
    · exact ⟨_, .load f t j ((Lift.not_step_keeps r hIS).2 t ht hr) hr hj hw
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR) (fun h ↦ w64_move (W.frame m hN hmN hIS) rfl (h64 h)) h13
        (bufG_next fg hb fun h ↦ absurd h hIS) (xo hx hIS), Nat.le_refl _, fun hj' ↦ absurd hj'.1 hIS⟩
  | entry t ht hr hw hR h12 hne hb hx =>
    by_cases hIS : IS r i m
    · have hs := entryJ_at (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb) (F := FGX p cura cv) hp hlib
        hnw hw (W.mapE m)
      have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
          (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
      obtain ⟨hq, l, m₁, hl, ⟨hw', hmem, h13', h12', hdf, hbx, hbp⟩, hat', hrg⟩ := stepAt_run hsys hsp ht hr hat hs hIS
      have hwl : WReg k sp p 196 l := ⟨hw'.1, by
        show l.data.regs.get64 .rsp = sp; rw [hrg]; exact hw'.2.1, by
        show l.data.regs.get64 .r14 = p; rw [hrg]; exact hw'.2.2⟩
      have e12 : reg l.data .r12 = reg t.st.data .r12 := by
        show l.data.regs.get64 .r12 = _; rw [hrg]; exact h12'
      have e13 : reg l.data .r13 = reg t.st.data .r13 := by
        show l.data.regs.get64 .r13 = _; rw [hrg]; exact h13'
      have hR' := (regs_load hat' hrg hmem hdf hbx hbp h13' hR).1
      exact ⟨_, ready_w hlib hnw W (by omega) hl hr hwl
        (fun hu ↦ cutJ196 hp W.nwF hu hR' (e12.trans h12) fun h ↦ hne (e12.symm.trans (h.trans e13)))
        (bufG_next fg hb fun _ ↦ hq) (xq hx hq),
        Nat.le_refl _, fun hj' ↦ absurd hj' (not_joins W fun _ ↦ quietW fg hq)⟩
    · exact ⟨_, .entry t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR) h12 hne
        (bufG_next fg hb fun h ↦ absurd h hIS) (xo hx hIS), Nat.le_refl _, fun hj' ↦ absurd hj'.1 hIS⟩
  | join t ht hr hw hcx hR h12 hne hx =>
    by_cases hIS : IS r i m
    · obtain ⟨-, l, hl, hpc', hrg, hcase⟩ :=
        join_step hsys hsp hp ht hr hw.1 hl201 hw.2.2 hnw (hmapE m) hcx hIS.2
      obtain ⟨hbe, l', hl', hdf, hso⟩ := join_frame hsys hsp hp ht hr hw.1 hl201 hw.2.2 hnw (hmapE m) hIS.2
      have hll : l' = l := congrArg Thr.st (Option.some.inj (hl'.symm.trans hl))
      subst hll
      have hwl : WReg k sp p 202 l' :=
        ⟨hpc', (hrg .rsp (by decide)).trans hw.2.1, (hrg .r14 (by decide)).trans hw.2.2⟩
      have hu := wat_of_wreg hwl (W.mapF (m + 1))
      have hat : At (RW sp) { t with st := l' } ((r.s (m + 1)).view (arch lib Call Spawn) i)
          (view l' ((r.s (m + 1)).view (arch lib Call Spawn) i)) := ⟨rfl, rw_refl _⟩
      have h0 := direct_empty hsp ht hr (by rw [hw.1]; exact hl201)
        (fun e ↦ hl201 (by rw [← hw.1, e]; exact hsys)) (flushAt_lock (hp.1.getElem?_of joinD_at rfl) hw.1)
        (show Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) from hIS.2)
      have hR' : WRegs sp cura q56 l' ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
        wregs_move (rw_locked W.apart hnw W.nwF (fun _ h ↦ .inl h) hbe h0 hso) (hrg .rbx (by decide))
          (hrg .rbp (by decide)) hdf hR
      have e12 : reg l'.data .r12 = g := (hrg .r12 (by decide)).trans h12
      have hx' : XAt r i cura cv (m + 1) :=
        hx.keep (keeps_locked (fun q h h' ↦ (W.xF q h).2 (.inl h')) hbe h0 hso)
      rcases hcase with ⟨hz, -, he, -⟩ | ⟨hz, hmem⟩
      · have hb : BufIn r i (m + 1) (InRange (wframe sp) 80) := by intro e he; rw [h0] at he; cases he
        obtain ⟨ph', hJ, hle⟩ := ready_intoJ (d := true) W hl hr hat
          (Lift.eventually_rel (fun _ _ h ↦ h.1) (wsegA hlib
            (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.1, h.2.1, fun _ ↦ h.2.2.trans e12⟩)
              (intoJ202 hp W.nwF hu hR' hz))))
          hb (joinedH_join hIS he) hx' ⟨m, rfl, hIS⟩
        exact ⟨ph', hJ, by simp only [drank] at hle; omega, fun _ ↦ ⟨rfl, by simp only [drank] at hle; omega⟩⟩
      · have hnj : ¬ JoinsAt r p i m := fun ⟨_, hne'⟩ ↦ hne' (by simp only [wordsAt, hmem])
        have hb : BufIn r i (m + 1) (fun q ↦ ¬ GenByte p q) := by intro e he; rw [h0] at he; cases he
        exact ⟨_, ready_w hlib hnw W (by omega) hl hr hwl (fun hu ↦ cutJ202 hp W.nwF hu hR' hz e12
          fun h ↦ hne ((hrg .r12 (by decide)).symm.trans (h.trans (hrg .r13 (by decide))))) hb hx', Nat.le_refl _,
          fun h ↦ absurd h hnj⟩
    · exact ⟨_, .join t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw hcx
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR) h12 hne (xo hx hIS), Nat.le_refl _,
        fun hj' ↦ absurd hj'.1 hIS⟩
  | into d t s mid ht hr hat hs hrest hb hj hx =>
    by_cases hIS : IS r i m
    · obtain ⟨hqf, l, m₁, hl, hm₁, hat', -⟩ := stepAt_run hsys hsp ht hr hat hs hIS
      have hq : Lift.QuietAt r i (WordByte p) m :=
        DrainWalk.quietAt_anti r i (fun q hq ↦ words_not_wframe W.apart hnw W.nwF hq) hqf
      have hb' : BufIn r i (m + 1) (InRange (wframe sp) 80) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ Classical.byContradiction (h y hy)
      obtain ⟨ph', hJ, hle⟩ := ready_intoJ W hl hr hat' (hrest _ hm₁) hb'
        (by rw [joinedH_quiet W.lw hIS hq]; exact hj) (hx.quiet hqf (fun q h ↦ (W.xF q h).1) (W.xown (m + 1)))
        ⟨m, rfl, hIS⟩
      exact ⟨ph', hJ, hle, fun hj' ↦ absurd hj' (not_joins W fun _ ↦ hq)⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨_, .into d t s mid ht' hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (W.frame m hN hmN hIS)) hs hrest
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hj) (xo hx hIS), Nat.le_refl _,
        fun hj' ↦ absurd hj'.1 hIS⟩
  | drain d n t₀ hnm ht₀ hr₀ hd har h12 hjn hbn hq hne hR₀ hW hx =>
    obtain ⟨J, hsafe⟩ := W.drain n t₀ ht₀ hr₀ hd har hjn hbn (m + 1) (by omega) hmN hN (fun m' h ↦ hpool m' (by omega))
      fun n' h1 h2 ↦ hne n' h1 (by omega)
    have hq' : Lift.Quiet r i (WordByte p) n (m + 1) := by
      rcases hsafe with ⟨hq', -⟩ | ⟨n', h1, h2, hq', -, t', ht', hr', hend⟩
      · exact hq'
      · rcases Nat.lt_or_ge m n' with h | h
        · rwa [show n' = m + 1 by omega] at hq'
        · exact absurd (ended_of ht' hr' hend) (hne n' h1 h)
    have hW' : FWords sp cura q56 ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
      by_cases hIS : IS r i m
      · exact fwords_move (W.drainW n t₀ ht₀ hr₀ hd har hjn hbn m hnm (by omega) hne hIS) hW
      · exact fwords_move (fun q hq ↦ (W.frame m hN hmN hIS q (.inl (fw_in hq))).symm) hW
    have hx' : XAt r i cura cv (m + 1) := by
      by_cases hIS : IS r i m
      · exact hx.keep (W.drainX n t₀ ht₀ hr₀ hd har hjn hbn m hnm (by omega) hne hIS)
      · exact xo hx hIS
    obtain ⟨ph', hJ, hle⟩ := ready_drainJ W.lw (by omega) ht₀ hr₀ hd har h12 hjn hbn hq'
      (fun n' h1 h2 ↦ hne n' h1 (by omega)) hR₀ hW' hx'
    exact ⟨ph', hJ, hle, fun hj ↦ absurd hj (not_joins W fun hIS ↦ hq' m hnm (Nat.lt_succ_self m) hIS)⟩
  | ret d t ht hr hw hR hj h12 hx =>
    by_cases hIS : IS r i m
    · obtain ⟨-, ⟨l, hl, hpc', hrg⟩, he, -⟩ := exit_step hsys hsp hp ht hr hw.1 hl205 hw.2.2 hnw (hmapX m)
        (exited_lt hi hT hj (hpool m (Nat.le_refl _))) hIS.2
      obtain ⟨hbe, l', hl', hdf, hso⟩ := exit_frame hsys hsp hp ht hr hw.1 hl205 hw.2.2 hnw (hmapX m) hIS.2
      have hll : l' = l := congrArg Thr.st (Option.some.inj (hl'.symm.trans hl))
      subst hll
      have h0 := direct_empty hsp ht hr (by rw [hw.1]; exact hl205)
        (fun e ↦ hl205 (by rw [← hw.1, e]; exact hsys)) (flushAt_lock (hp.1.getElem?_of exitD_at rfl) hw.1)
        (show Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) from hIS.2)
      have hb : BufIn r i (m + 1) (fun q ↦ ¬ GenByte p q) := by intro e he; rw [h0] at he; cases he
      have hwl : WReg k sp p 206 l' := ⟨hpc', (hrg .rsp).trans hw.2.1, (hrg .r14).trans hw.2.2⟩
      have hR' : WRegs sp cura q56 l' ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
        wregs_move (rw_locked W.apart hnw W.nwF (fun _ h ↦ .inr h) hbe h0 hso) (hrg .rbx) (hrg .rbp) hdf hR
      exact ⟨_, ready_w hlib hnw W (by omega) hl hr hwl
        (fun hu ↦ cutJ206 (f := d) hp W.nwF hu hR' fun hd ↦ (hrg .r12).trans (h12 hd)) hb
        (hx.keep (keeps_locked (fun q h h' ↦ (W.xF q h).2 (.inr h')) hbe h0 hso)),
        by cases d <;> decide, fun hj' ↦ absurd he hj'.2⟩
    · exact ⟨_, .ret d t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR) (by rw [joinedH_other hIS]; exact hj) h12 (xo hx hIS),
        Nat.le_refl _, fun hj' ↦ absurd hj'.1 hIS⟩
  | stop n₀ hle hst => exact absurd hst (hns n₀ hle)
  | off f n₀ t₀ han hle ht₀ hw₀ hR₀ h64₀ h13 hnb hbl hX₀ =>
    have hW := W.off n₀ (.inr ⟨t₀, ht₀, hw₀, hR₀, h64₀, fun _ _ _ _ ↦ .inr trivial, hX₀⟩) m hle hnb
      (fun m' _ h2 ↦ hns m' h2) hN hmN
    have hnj : ¬ JoinsAt r p i m := not_joins W hW.1
    have hP := hpark n₀ t₀ ht₀ hw₀ hR₀ h64₀ hX₀ m hle hpool (fun m' _ h2 ↦ hns m' h2) hnb hN hmN
    have hb' : BufIn r i (m + 1) (fun q ↦ ¬ GenByte p q) := bufIn_next (hbl m hle (Nat.le_refl _)) hP.1
    by_cases hB : Back k r i (m + 1)
    · obtain ⟨t, ht, hr, hrsp, h14, hR, h66, hx⟩ := hW.2 hB
      obtain ⟨t', ht', h13', h195⟩ := hP.2 hB
      rw [ht] at ht'; cases ht'
      obtain ⟨t'', ht'', hpc⟩ := hB
      rw [ht] at ht''; cases ht''
      rcases hpc with hpc | hpc | hpc
      · exact ⟨_, ready_w hlib hnw W (by omega) ht hr ⟨hpc, hrsp, h14⟩
          (fun hu ↦ cutJ55 hp W.nwF hu hR fun hf ↦ h13'.trans (h13 hf)) hb' hx, Nat.le_refl _,
          fun h ↦ absurd h hnj⟩
      · exact ⟨_, ready_w hlib hnw W (by omega) ht hr ⟨hpc, hrsp, h14⟩
          (fun hu ↦ cutJ66 hp W.nwF hu hR (h66 hpc) fun hf ↦ h13'.trans (h13 hf)) hb' hx, Nat.le_refl _,
          fun h ↦ absurd h hnj⟩
      · obtain ⟨hne, l, hl1, hl2, h12⟩ := h195 hpc
        have hg : reg t.st.data .r12 = g := by
          rw [h12, gen_view (hbl l hl1 hl2)]; exact hG l (by omega) (by omega)
        cases f
        · exact ⟨_, .entry t ht hr ⟨hpc, hrsp, h14⟩ hR hg hne hb' hx, Nat.le_refl _, fun h ↦ absurd h hnj⟩
        · exact absurd (hg.trans (h13'.trans (h13 rfl)).symm) hne
    · refine ⟨_, .off f n₀ t₀ han (by omega) ht₀ hw₀ hR₀ h64₀ h13 (fun m' h1 h2 ↦ ?_) (fun l h1 h2 ↦ ?_) hX₀,
        Nat.le_refl _, fun h ↦ absurd h hnj⟩
      · rcases Nat.lt_or_ge m' (m + 1) with h | h
        · exact hnb m' h1 (by omega)
        · rw [show m' = m + 1 by omega]; exact hB
      · rcases Nat.lt_or_ge l (m + 1) with h | h
        · exact hbl l h1 (by omega)
        · rw [show l = m + 1 by omega]; exact hb'

/-- **Joined after a join, as `WPos` stands**: on the way into `drain`, in it, back at the exit, or stopped. -/
theorem jpos_of_wpos {Bo : BitVec 64 → Prop} {m : Nat}
    (h : WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m)
    (hj : JoinedH r p i m) :
    ∃ ph, JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a m ph := by
  cases h with
  | free _ _ _ _ _ _ _ _ _ hn _ => exact absurd hj hn
  | load _ _ _ _ _ _ _ _ _ hn _ => exact absurd hj hn
  | join _ _ _ _ _ _ _ _ hn _ => exact absurd hj hn
  | into t s mid ht hr hat hs hrest hb hj' hx =>
    exact ⟨_, .into false t s mid ht hr hat hs.1 (fun s' hm ↦ eventually_weaken _ _ _ _
      (fun _ h ↦ ⟨h.1, h.2, fun h' ↦ absurd h' (by decide)⟩)
      (Lift.eventually_rel (fun _ _ h ↦ h.1) (hrest s' hm))) hb hj' hx⟩
  | drain n t₀ hnm ht₀ hr₀ hd har hjn hbn hq hne hR₀ hW hx =>
    exact ⟨_, .drain false n t₀ hnm ht₀ hr₀ hd har (fun h' ↦ absurd h' (by decide)) hjn hbn hq hne hR₀ hW hx⟩
  | ret t ht hr hw hR hj' hx _ => exact ⟨_, .ret false t ht hr hw hR hj' (fun h' ↦ absurd h' (by decide)) hx⟩
  | stop n₀ hle hst => exact ⟨_, .stop n₀ hle hst⟩
  | off _ _ _ _ hn => exact absurd hj hn

include hsys hsp hp hlib hnw W in
/-- **Along the run after the join at `a`**: where the generation stays `g`, the worker stands somewhere, of rank at
least `2` after any later join. -/
theorem jpos_run (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8)
    (hi : 1 ≤ i) (hT : i < T) (hpark : ParkBack k r p sp cura q56 cv T i N) {c : Nat}
    (hpool : ∀ m' ≤ c, PoolAt r p T m')
    (hns : ∀ n₀ ≤ c, ¬ StopAt r i n₀) (hN : NoStopBefore r T c) (hcN : c ≤ N)
    (hG : ∀ l, a < l → l ≤ c → BitVec.ofNat 64 (wordsAt (r.s l).mem p).gen = g) {ph₀ : Nat}
    (h0 : JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a (a + 1) ph₀) :
    ∀ e, a + 1 + e ≤ c → ∃ ph, JPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv g i a
      (a + 1 + e) ph ∧ ∀ b, a < b → b < a + 1 + e → JoinsAt r p i b → 2 ≤ ph
  | 0, _ => ⟨ph₀, h0, fun _ h1 h2 ↦ absurd h2 (by omega)⟩
  | e + 1, hc => by
    obtain ⟨ph, hJ, h2⟩ := jpos_run hl201 hl205 hmapE hmapX hi hT hpark hpool hns hN hcN hG h0 e (by omega)
    obtain ⟨ph', hJ', hle, hj⟩ := jpos_step hsys hsp hp hlib hnw W hl201 hl205 hmapE hmapX hi hT hpark (by omega)
      (fun m' h ↦ hpool m' (by omega)) (fun n₀ h ↦ hns n₀ (by omega)) (fun m' h ↦ hN m' (by omega)) (by omega)
      (fun l h1 h2 ↦ hG l h1 (by omega)) hJ
    refine ⟨ph', hJ', fun b h1 h3 hb ↦ ?_⟩
    rcases Nat.lt_or_ge b (a + 1 + e) with h | h
    · exact (h2 b h1 h hb).trans hle
    · rw [show b = a + 1 + e by omega] at hb; exact (hj hb).2

end

/-! ## Three joins of a worker -/

/-- **Between the first and the third of any three joins of a worker, the generation moves**, where the pool's
invariant held up to the third. -/
theorem gen_moves_between (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib)
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)}
    {p : BitVec 64} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T i N : Nat} {sp cura q56 cv : BitVec 64}
    (W : WorkerHyp k r p sp cura q56 cv T i N)
    (hx0 : Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 i → XAt r i cura cv 0)
    (hpark : ParkBack k r p sp cura q56 cv T i N) (hi : 1 ≤ i) (hT : i < T) {a b c : Nat} (hab : a < b) (hbc : b < c)
    (ha : JoinsAt r p i a) (hb : JoinsAt r p i b) (hc : JoinsAt r p i c) (hpool : ∀ m' ≤ c, PoolAt r p T m')
    (hns : ∀ n₀ ≤ c, ¬ StopAt r i n₀) (hN : NoStopBefore r T (c + 1)) (hcN : c < N) :
    ∃ s, a < s ∧ s < c ∧ GenMoves r p s := by
  by_contra hno
  have hst : ∀ e, a + 1 + e ≤ c → (wordsAt (r.s (a + 1 + e)).mem p).gen = (wordsAt (r.s (a + 1)).mem p).gen := by
    intro e
    induction e with
    | zero => intro _; rfl
    | succ e ih =>
      intro he
      rw [← ih (by omega)]
      exact Decidable.not_not.1 fun hm ↦ hno ⟨a + 1 + e, by omega, by omega, hm⟩
  have hG : ∀ l, a < l → l ≤ c →
      BitVec.ofNat 64 (wordsAt (r.s l).mem p).gen = BitVec.ofNat 64 (wordsAt (r.s (a + 1)).mem p).gen :=
    fun l h1 h2 ↦ by
      have := hst (l - (a + 1)) (by omega)
      rw [show a + 1 + (l - (a + 1)) = l by omega] at this
      rw [this]
  have hw := wpos_upto hsys hsp hp hlib hnw W offBuf_all (fun _ _ _ _ ↦ .inr trivial) hx0 hl201 hl205 hmapE hmapX hi
    hT hpool (fun m' h ↦ hN m' (by omega)) hcN.le (a + 1) (by omega)
  obtain ⟨ph₀, h0⟩ := jpos_of_wpos (g := BitVec.ofNat 64 (wordsAt (r.s (a + 1)).mem p).gen) (a := a) hw (.inl ha)
  obtain ⟨ph, hJ, h2⟩ := jpos_run hsys hsp hp hlib hnw W hl201 hl205 hmapE hmapX hi hT hpark hpool hns
    (fun m' h ↦ hN m' (by omega)) hcN.le hG h0
    (c - (a + 1)) (by omega)
  rw [show a + 1 + (c - (a + 1)) = c by omega] at hJ h2
  obtain ⟨_, _, _, hj⟩ :=
    jpos_step hsys hsp hp hlib hnw W hl201 hl205 hmapE hmapX hi hT hpark (by omega) hpool hns hN hcN hG hJ
  have := h2 b hab hbc hb
  have := (hj hc).1
  omega

end

/-! ## The count -/

/-- **Three naturals, none between two others**: a set with no `a < b < c` has at most two elements. -/
theorem card_le_two {A : Finset Nat} (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → False) : A.card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (by omega : 2 < A.card)
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact h x hx y hy z hz (by omega) (by omega)
    | exact h x hx z hz y hy (by omega) (by omega)
    | exact h y hy x hx z hz (by omega) (by omega)
    | exact h y hy z hz x hx (by omega) (by omega)
    | exact h z hz x hx y hy (by omega) (by omega)
    | exact h z hz y hy x hx (by omega) (by omega)

/-- A union of `s.card` sets of at most `n` elements each has at most `s.card * n`. -/
theorem card_biUnion_le_mul {s : Finset Nat} {f : Nat → Finset Nat} {n : Nat} (h : ∀ a ∈ s, (f a).card ≤ n) :
    (s.biUnion f).card ≤ s.card * n := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.succ_mul]
    have h1 := Finset.card_union_le (f a) (s.biUnion f)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    omega

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat}
  (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
  (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)}
  {p : BitVec 64} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8)
  (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T : Nat}
  (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
  (sp cura q56 cv : Nat → BitVec 64) {N : Nat}
  (hW : ∀ i, 1 ≤ i → i < T → WorkerHyp k r p (sp i) (cura i) (q56 i) (cv i) T i N)
  (hx0 : ∀ i, 1 ≤ i → i < T →
    Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k r p (sp i) (cura i) (q56 i) i → XAt r i (cura i) (cv i) 0)

include hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT hW hx0 in
/-- **How the entry word moves**, where the pool's invariant held up to the move, below the horizon: it stays, or
closes, or opens to `0` (the opening's store landing), or, open, is one more by a worker's join. -/
theorem entry_moves (hgen : GenSite r p) {m : Nat} (hpool : ∀ m' ≤ m, PoolAt r p T m')
    (hns : ∀ m' ≤ m, ∀ j, 1 ≤ j → j < T → ¬ StopAt r j m') (hmN : m < N) :
    (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry ∨
      Closed (wordsAt (r.s (m + 1)).mem p).entry ∨
      (Closed (wordsAt (r.s m).mem p).entry ∧ (wordsAt (r.s (m + 1)).mem p).entry = 0) ∨
      (¬ Closed (wordsAt (r.s m).mem p).entry ∧
        (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry + 1 ∧ 1 ≤ r.who m ∧ r.who m < T ∧
        JoinsAt r p (r.who m) m) := by
  have hc := (hpool m (Nat.le_refl _)).1
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · rcases Nat.eq_zero_or_pos (r.who m) with h0 | h1
    · by_cases hch : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry
      · exact .inl hch
      · exact .inr (.inl (hgen.entry0 m h0 (h0 ▸ hs) hch))
    · have hTm := hT m hs
      rcases worker_wstep hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp cura q56 cv hW hx0 m hpool
          (fun n₀ h j h1 h2 ↦ hns n₀ (by omega) j h1 h2) hmN h1 hs with
        hq | ⟨t, ht, hr, hpc, hb, hcx, hax, -⟩ | ⟨t, ht, hr, hpc, hb, hn⟩
      · exact .inl (wordsSame_of_quietAt hs hq ((hW _ h1 hTm).lw (m + 1))).1
      · obtain ⟨-, _, -, -, -, ⟨-, hrax, he, -⟩ | ⟨-, hmem⟩⟩ :=
          join_step hsys hsp hp ht hr hpc hl201 hb hnw (hmapE m) hcx hs
        · have hopen : ¬ Closed (wordsAt (r.s m).mem p).entry := by unfold Closed closedBit; omega
          exact .inr (.inr (.inr ⟨hopen, he, h1, hTm, ⟨rfl, hs⟩, by omega⟩))
        · exact .inl (by simp only [wordsAt, hmem])
      · exact .inl (exit_step hsys hsp hp ht hr hpc hl205 hb hnw (hmapX m)
          (exited_lt h1 hTm hn (hpool m (Nat.le_refl _))) hs).2.2.1
  · rcases (flush_words hc hfl).2 with ⟨-, he, -⟩ | ⟨e, B, hb, -, hm⟩
    · exact .inl he
    · have hcl := (hc.quiet (by rw [hb]; exact List.cons_ne_nil _ _)).1
      have hmem : e ∈ wordEnts p ((r.s m).buf 0) := by rw [hb]; exact List.mem_cons_self
      rcases wordEnts_isZ hc hmem with hz | hz
      · refine .inl ?_
        show wordOf (r.s (m + 1)).mem (p + 256#64) 8 = wordOf (r.s m).mem (p + 256#64) 8
        rw [hm]; exact apply_off (fun x hx ↦ exited_not_entry (hz.bytes x hx).1) _
      · refine .inr (.inr (.inl ⟨hcl, ?_⟩))
        show wordOf (r.s (m + 1)).mem (p + 256#64) 8 = 0
        rw [hm]; exact apply_zero hz _
  · exact .inl (by rw [he])

open Classical in
include hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT hW hx0 in
/-- **The entry word counts joins since it last opened**: open at `M`, it has been open since some `w`, and is at
most the number of workers' joins from `w` to `M`. -/
theorem entry_le_joins (hgen : GenSite r p) :
    ∀ M, M ≤ N → (∀ m' ≤ M, PoolAt r p T m') → (∀ m' ≤ M, ∀ j, 1 ≤ j → j < T → ¬ StopAt r j m') →
      ¬ Closed (wordsAt (r.s M).mem p).entry →
      ∃ w ≤ M, (∀ l, w ≤ l → l ≤ M → ¬ Closed (wordsAt (r.s l).mem p).entry) ∧
        (wordsAt (r.s M).mem p).entry ≤
          ((Finset.Ico w M).filter fun s ↦ 1 ≤ r.who s ∧ r.who s < T ∧ JoinsAt r p (r.who s) s).card
  | 0, _, _, _, hopen => ⟨0, Nat.le_refl _, fun l _ h ↦ by rw [show l = 0 by omega]; exact hopen, by
      rw [hgen.start hopen]; exact Nat.zero_le _⟩
  | M + 1, hMN, hpool, hns, hopen => by
    have hpM : ∀ m' ≤ M, PoolAt r p T m' := fun m' h ↦ hpool m' (by omega)
    have hnM : ∀ m' ≤ M, ∀ j, 1 ≤ j → j < T → ¬ StopAt r j m' := fun m' h ↦ hns m' (by omega)
    have hext : ∀ w, (∀ l, w ≤ l → l ≤ M → ¬ Closed (wordsAt (r.s l).mem p).entry) →
        ∀ l, w ≤ l → l ≤ M + 1 → ¬ Closed (wordsAt (r.s l).mem p).entry := fun w hw l h1 h2 ↦ by
      rcases Nat.lt_or_ge l (M + 1) with h | h
      · exact hw l h1 (by omega)
      · rw [show l = M + 1 by omega]; exact hopen
    rcases entry_moves hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp cura q56 cv hW hx0 hgen hpM hnM (by omega) with
      he | hcl | ⟨-, h0⟩ | ⟨ho, he, hw1, hwT, hj⟩
    · have ho : ¬ Closed (wordsAt (r.s M).mem p).entry := by rw [← he]; exact hopen
      obtain ⟨w, hw, hl, hle⟩ := entry_le_joins hgen M (by omega) hpM hnM ho
      refine ⟨w, by omega, hext w hl, ?_⟩
      rw [he]
      refine hle.trans (Finset.card_le_card fun s hs ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      exact ⟨⟨hs.1.1, by omega⟩, hs.2⟩
    · exact absurd hcl hopen
    · exact ⟨M + 1, Nat.le_refl _, fun l h1 h2 ↦ by rw [show l = M + 1 by omega]; exact hopen, by
        rw [h0]; exact Nat.zero_le _⟩
    · obtain ⟨w, hw, hl, hle⟩ := entry_le_joins hgen M (by omega) hpM hnM ho
      refine ⟨w, by omega, hext w hl, ?_⟩
      have hss : ((Finset.Ico w M).filter fun s ↦ 1 ≤ r.who s ∧ r.who s < T ∧ JoinsAt r p (r.who s) s) ⊂
          ((Finset.Ico w (M + 1)).filter fun s ↦ 1 ≤ r.who s ∧ r.who s < T ∧ JoinsAt r p (r.who s) s) := by
        refine (Finset.ssubset_iff_of_subset fun s hs ↦ ?_).2 ⟨M, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
          exact ⟨⟨hs.1.1, by omega⟩, hs.2⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨hw, by omega⟩, hw1, hwT, hj⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have := Finset.card_lt_card hss
      omega

open Classical in
include hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hW hx0 in
/-- **A worker joins at most four times while the entry word stays open**: the generation moves at most once then
(`GenSite.once`), and on either side of the move no three joins (`gen_moves_between`). -/
theorem worker_joins_le (hpark : ∀ i, 1 ≤ i → i < T → ParkBack k r p (sp i) (cura i) (q56 i) (cv i) T i N)
    (hgen : GenSite r p) {j : Nat}
    (hj1 : 1 ≤ j) (hjT : j < T) {w M : Nat} (hopen : ∀ l, w ≤ l → l ≤ M → ¬ Closed (wordsAt (r.s l).mem p).entry)
    (hpool : ∀ m' ≤ M, PoolAt r p T m') (hns : ∀ m' ≤ M, ¬ StopAt r j m') (hN : NoStopBefore r T M) (hMN : M ≤ N) :
    ((Finset.Ico w M).filter fun s ↦ JoinsAt r p j s).card ≤ 4 := by
  have hmem : ∀ x ∈ (Finset.Ico w M).filter (fun s ↦ JoinsAt r p j s), w ≤ x ∧ x < M ∧ JoinsAt r p j x :=
    fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hbetween : ∀ a ∈ (Finset.Ico w M).filter (fun s ↦ JoinsAt r p j s),
      ∀ b ∈ (Finset.Ico w M).filter (fun s ↦ JoinsAt r p j s),
      ∀ c ∈ (Finset.Ico w M).filter (fun s ↦ JoinsAt r p j s), a < b → b < c →
        ∃ s, a < s ∧ s < c ∧ GenMoves r p s := fun a ha b hb c hc hab hbc ↦
    gen_moves_between hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX (hW j hj1 hjT) (hx0 j hj1 hjT) (hpark j hj1 hjT)
      hj1 hjT hab hbc
      (hmem a ha).2.2 (hmem b hb).2.2 (hmem c hc).2.2 (fun m' h ↦ hpool m' (by have := (hmem c hc).2.1; omega))
      (fun m' h ↦ hns m' (by have := (hmem c hc).2.1; omega))
      (fun m' h ↦ hN m' (by have := (hmem c hc).2.1; omega)) (by have := (hmem c hc).2.1; omega)
  have huniq : ∀ s s', w ≤ s → s < M → w ≤ s' → s' < M → GenMoves r p s → GenMoves r p s' → s = s' := by
    intro s s' h1 h2 h3 h4 hs hs'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨c, hc1, hc2, hc⟩ := hgen.once s s' h hs hs'
      exact hopen c (by omega) (by omega) hc
    · obtain ⟨c, hc1, hc2, hc⟩ := hgen.once s' s h hs' hs
      exact hopen c (by omega) (by omega) hc
  by_cases hm : ∃ s, w ≤ s ∧ s < M ∧ GenMoves r p s
  · obtain ⟨s₀, h1, h2, hs₀⟩ := hm
    rw [← Finset.card_filter_add_card_filter_not (fun x ↦ x ≤ s₀)]
    have c1 := card_le_two (A := ((Finset.Ico w M).filter fun s ↦ JoinsAt r p j s).filter fun x ↦ x ≤ s₀)
      fun a ha b hb c hc hab hbc ↦ by
        rw [Finset.mem_filter] at ha hb hc
        obtain ⟨s, hs1, hs2, hs⟩ := hbetween a ha.1 b hb.1 c hc.1 hab hbc
        have := huniq s s₀ (by have := (hmem a ha.1).1; omega) (by omega) h1 h2 hs hs₀
        omega
    have c2 := card_le_two (A := ((Finset.Ico w M).filter fun s ↦ JoinsAt r p j s).filter fun x ↦ ¬ x ≤ s₀)
      fun a ha b hb c hc hab hbc ↦ by
        rw [Finset.mem_filter] at ha hb hc
        obtain ⟨s, hs1, hs2, hs⟩ := hbetween a ha.1 b hb.1 c hc.1 hab hbc
        have := huniq s s₀ (by have := (hmem a ha.1).1; omega) (by have := (hmem c hc.1).2.1; omega) h1 h2 hs hs₀
        omega
    omega
  · have := card_le_two (A := (Finset.Ico w M).filter fun s ↦ JoinsAt r p j s) fun a ha b hb c hc hab hbc ↦ by
      obtain ⟨s, hs1, hs2, hs⟩ := hbetween a ha b hb c hc hab hbc
      exact hm ⟨s, by have := (hmem a ha).1; omega, by have := (hmem c hc).2.1; omega, hs⟩
    omega

open Classical in
include hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT hW hx0 in
/-- **`JoinsBounded`, derived**: with fewer than `2^32` threads, the workers' premises (`WorkerHyp`, and the parking
path's `ParkBack`) and the sites' premise on the generation (`GenSite`), the entry word, while open where the pool's
invariant held up to the moment and no worker has stood at a stop entry, is at most `4 (T - 1)`, below
`2^63 - 1`. -/
theorem joinsBounded_of (hT32 : T < 2 ^ 32)
    (hpark : ∀ i, 1 ≤ i → i < T → ParkBack k r p (sp i) (cura i) (q56 i) (cv i) T i N)
    (hgen : GenSite r p) : JoinsBounded r p T N := by
  intro M hMN hpool hns hopen
  obtain ⟨w, -, hw, hle⟩ :=
    entry_le_joins hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp cura q56 cv hW hx0 hgen M hMN.le hpool hns hopen
  have hsub : ((Finset.Ico w M).filter fun s ↦ 1 ≤ r.who s ∧ r.who s < T ∧ JoinsAt r p (r.who s) s) ⊆
      (Finset.Ico 1 T).biUnion fun j ↦ (Finset.Ico w M).filter fun s ↦ JoinsAt r p j s := fun s hs ↦ by
    simp only [Finset.mem_filter] at hs
    exact Finset.mem_biUnion.2 ⟨r.who s, Finset.mem_Ico.2 ⟨hs.2.1, hs.2.2.1⟩, Finset.mem_filter.2 ⟨hs.1, hs.2.2.2⟩⟩
  have h1 := (Finset.card_le_card hsub).trans (card_biUnion_le_mul fun j hj ↦
    worker_joins_le hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX sp cura q56 cv hW hx0 hpark hgen (Finset.mem_Ico.1 hj).1
      (Finset.mem_Ico.1 hj).2 hw hpool (fun m' h ↦ hns m' h j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
      (fun m' h j' h1 h2 ↦ hns m' (by omega) j' h1 h2) hMN.le)
  rw [Nat.card_Ico] at h1
  have h63 : closedBit = 9223372036854775808 := by unfold closedBit; norm_num
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  rw [h63]; rw [h32] at hT32
  omega

include hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT hW hx0 in
/-- **The pool's invariant along a run, up to the first stop, the joins bounded**: `poolInv_run_loop` with
`JoinsBounded` from `joinsBounded_of`. What stays: fewer than `2^32` threads, the parking path's `ParkBack` (from
PoolOff's theorem with `ParkAt` at each parking), the sites' `GenSite` and their keeping of the invariant (`hsite`),
and the workers' `WorkerHyp`. -/
theorem poolInv_run_gen (hT32 : T < 2 ^ 32)
    (hpark : ∀ i, 1 ≤ i → i < T → ParkBack k r p (sp i) (cura i) (q56 i) (cv i) T i N)
    (hgen : GenSite r p) (h0 : PoolAt r p T 0)
    (hsite : ∀ m, (∀ m' ≤ m, PoolAt r p T m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1)) :
    ∀ M, NoStopBefore r T M → M ≤ N → PoolAt r p T M :=
  poolInv_run_loop hsys hsp hp hlib hl201 hl205 r hnw hmapE hmapX
    (joinsBounded_of hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp cura q56 cv hW hx0 hT32 hpark hgen) h0 hT
      hsite sp cura q56 cv hW hx0

end
end ProverAsm.Threads.Pool
