module

public import ProverAsm.Bus.X64.Balance.Runs.TaskLoop
import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.Balance.Call
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# Walks of `leaf::prove_balance` over the frame and parts of held blocks

- `pG`: the ghosts of such a walk, a list from `18` on. `Walk`: what it starts from; its regions after the frame are parts of held blocks, GOT slots and others that the walk only reads.
- `Walk.go`: the walk, each leaf as its check says. `Walk.still`, `Walk.calls`: what the cut keeps at a leaf that writes only the frame. `Walk.wrote`: the same where it writes one region too. `Walk.word`: a word that it leaves.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Whir.Rec.Kit

@[expose] public section

/-- **Ghosts**: `17` the frame's start, `18 + i` entry `i` of `vs`. -/
def pG (m0 : MachineData) (vs : List (BitVec 64)) (i : Nat) : BitVec 64 := if i = 17 then rspOf m0 - BitVec.ofNat 64 (2456 + 8) else vs.getD (i - 18) 0

/-- A part of a held block. -/
def PartOf (own : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop := 0 < r.2 ∧ ∃ b ∈ own, ∃ o, r.1 = off b.1 o ∧ o + r.2 ≤ b.2

/-- The address of offset `o` in region `r`: the frame, then `rs`. -/
def adr (c : Call) (rs : List (BitVec 64 × Nat)) : Nat → Nat → BitVec 64
  | 0, o => bf c.m0 (o - 8)
  | r + 1, o => off (rs.getD r (0, 0)).1 o

/-- The words `ws` of a template, at `d`. -/
def WordsAt [Kraken.Labels] (c : Call) (rs : List (BitVec 64 × Nat)) (env : Env) (d : DataMem) : List Write → Prop
  | [] => True
  | w :: ws => (w.n = 8 ∧ 8 ≤ w.off + 8 * w.r ∧ w.r ≤ rs.length ∧ WordAt d (adr c rs w.r w.off) 8 (w.v.eval env).toNat) ∧ WordsAt c rs env d ws

/-- The registers `ps` of a template, at `d`. -/
def RegsAt [Kraken.Labels] (env : Env) (d : MachineData) : List (Reg64 × Sym) → Prop
  | [] => True
  | p :: ps => reg d p.1 = p.2.eval env ∧ RegsAt env d ps

/-- **The start of a walk** from the template `A` with the ghosts `g`, its regions after the frame `rs`. -/
structure Walk [Host] (k : Nat) (c : Call) (own : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (rs : List (BitVec 64 × Nat)) (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  entry : AtEntry c
  placed : Placed balanceCode k
  stack : 2464 ≤ c.S
  body : Body c σ' lines own 0 st.data
  pc : st.pc = Host.addrOf (k + A.i)
  regions : A.regions g = ProverAsm.Whir.Open.frameReg c.m0 2456 64 :: rs
  parts : ∀ r ∈ rs, PartOf own r ∨ (∃ l ∈ runtimeSyms, r = (gotAddr l, 8)) ∨ ProverAsm.Whir.Open.Seen c.S c.m0 64 st.data.dmem r
  apart : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  regs : ∃ ps, A.regs = (.rsp, .ptr 0 8) :: ps ∧ RegsAt (A.envAt k g st.data) st.data ps
  words : WordsAt c rs (A.envAt k g st.data) st.data.dmem A.words
  aliases : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2
  labels : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.label! p.1).toBitVec
  bounds : ∃ os : List Nat, A.bounds = os.map (fun o ↦ alignFactAt 0 (o + 8) 16) ∧ ∀ o ∈ os, o % 16 = 0 ∧ o < 2456
  vregs : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)

/-- A template with the regions `rs` after the frame. -/
def regTmpl (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) (al : List (Sym × Nat × Int) := []) (os : List Nat := []) : Cut2 :=
  { levTmpl i regs words ret with rs := (17, 2536) :: rs, aliases := al, bounds := os.map fun o ↦ alignFactAt 0 (o + 8) 16 }

/-- The same, region 1 the GOT slot of `l`, at ghost 18. -/
def gotTmpl (l : Label) (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) (al : List (Sym × Nat × Int) := []) (os : List Nat := []) : Cut2 :=
  { regTmpl i ((18, 8) :: rs) regs (⟨1, 0, 8, .label l⟩ :: words) ret al os with labels := [(gotLabel l, 1)], ro := [1] }

/-- The regions `rs` of a template, at the ghosts. -/
def regsOf (m0 : MachineData) (vs : List (BitVec 64)) (rs : List (Nat × Nat)) : List (BitVec 64 × Nat) := rs.map fun p ↦ (pG m0 vs p.1, p.2)

/-- Each leaf of the walk from `A` to the cuts `cs` is as `p` says. -/
def walkOk (cs : List Nat) (A : Cut2) (p : Leaf → Bool) : Bool := match run balanceCode jumpTargets cs A.i A.S with
  | some lv => lv.all fun lf ↦ stopOk A lf && p lf
  | none => false

end

public section

section
variable [Kraken.Labels] {env : Env} {d : DataMem} {a : BitVec 64} {i v : Nat}

omit [Kraken.Labels] in
theorem env_vars [Host] {A : Cut2} {k i : Nat} {g : Nat → BitVec 64} {m : MachineData} : (A.envAt k g m).vars i = g i := rfl

theorem var_eval : (Sym.var i).eval env = env.vars i := by simp only [Sym.eval]

/-- The word of a ghost. -/
theorem wv (h : WordAt d a 8 (env.vars i).toNat) : WordAt d a 8 ((Sym.var i).eval env).toNat := by rw [var_eval]; exact h

omit [Kraken.Labels] in
theorem wn (h : WordAt d a 8 v) : WordAt d a 8 (BitVec.ofNat 64 v).toNat := by rw [word_nat h]; exact h

omit [Kraken.Labels] in
theorem un (h : UsizeAt d a v) : WordAt d a 8 (BitVec.ofNat 64 v).toNat := wn (ProverAsm.Bus.X64.wordAt_of_usizeAt h)

omit [Kraken.Labels] in
/-- A word that is a `usize`. -/
theorem wordU (h : WordAt d a 8 v) : UsizeAt d a v := ProverAsm.Bus.X64.usizeAt_of_wordAt h (h.2 ▸ wordOf_lt_pow _ _ 8)

theorem regsAt_mem {m : MachineData} : ∀ {ps : List (Reg64 × Sym)}, RegsAt env m ps → ∀ p ∈ ps, reg m p.1 = p.2.eval env
  | _ :: _, h, _, hp => (List.mem_cons.mp hp).elim (fun e ↦ e ▸ h.1) fun hp ↦ regsAt_mem h.2 _ hp

theorem wordsAt_mem {c : Call} {rs : List (BitVec 64 × Nat)} : ∀ {ws : List Write}, WordsAt c rs env d ws → ∀ w ∈ ws, w.n = 8 ∧ 8 ≤ w.off + 8 * w.r ∧ w.r ≤ rs.length ∧ WordAt d (adr c rs w.r w.off) 8 (w.v.eval env).toNat
  | _ :: _, h, _, hp => (List.mem_cons.mp hp).elim (fun e ↦ e ▸ h.1) fun hp ↦ wordsAt_mem h.2 _ hp

end

section
variable {m0 : MachineData} {vs : List (BitVec 64)}

theorem pG_18 {v0 : BitVec 64} : pG m0 (v0 :: vs) 18 = v0 := rfl
theorem pG_19 {v0 v1 : BitVec 64} : pG m0 (v0 :: v1 :: vs) 19 = v1 := rfl
theorem pG_20 {v0 v1 v2 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: vs) 20 = v2 := rfl
theorem pG_21 {v0 v1 v2 v3 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: vs) 21 = v3 := rfl
theorem pG_22 {v0 v1 v2 v3 v4 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: vs) 22 = v4 := rfl
theorem pG_23 {v0 v1 v2 v3 v4 v5 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: vs) 23 = v5 := rfl
theorem pG_24 {v0 v1 v2 v3 v4 v5 v6 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: vs) 24 = v6 := rfl
theorem pG_25 {v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: vs) 25 = v7 := rfl
theorem pG_26 {v0 v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: vs) 26 = v8 := rfl
theorem pG_27 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: vs) 27 = v9 := rfl
theorem pG_28 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: vs) 28 = v10 := rfl
theorem pG_29 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: vs) 29 = v11 := rfl
theorem pG_30 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: vs) 30 = v12 := rfl
theorem pG_31 {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 : BitVec 64} : pG m0 (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: vs) 31 = v13 := rfl

end

theorem walkOk_run {cs : List Nat} {A : Cut2} {p : Leaf → Bool} (h : walkOk cs A p = true) : ∃ lv, run balanceCode jumpTargets cs A.i A.S = some lv ∧ ∀ lf ∈ lv, stopOk A lf = true ∧ p lf = true := by
  unfold walkOk at h
  split at h
  · rename_i lv hw
    exact ⟨lv, hw, fun lf hlf ↦ Bool.and_eq_true_iff.mp (List.all_eq_true.mp h lf hlf)⟩
  · cases h

theorem PartOf.sub {own : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} (h : PartOf own r) (hw : ∀ b ∈ own, NoWrap b.1 b.2) : ∃ b ∈ own, NoWrap r.1 r.2 ∧ b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2 ∧ ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q := by
  obtain ⟨h0, b, hb, o, e, ho⟩ := h
  have hw := hw b hb
  have hw' := hw
  unfold NoWrap at hw'
  have e1 : r.1.toNat = b.1.toNat + o := by rw [e]; exact toNat_add_ofNat _ _ (by omega)
  have hr : NoWrap r.1 r.2 := by unfold NoWrap; omega
  exact ⟨b, hb, hr, by omega, by omega, fun q hq ↦ by
    have := (NativeRustcX64.Sym.inRange_iff hr).mp hq
    exact (NativeRustcX64.Sym.inRange_iff hw).mpr (by omega)⟩

/-- The first bytes of a block. -/
theorem partOf_head {own : List (BitVec 64 × Nat)} {p : BitVec 64} {n N : Nat} (hb : (p, N) ∈ own) (hn : 0 < n) (h : n ≤ N) : PartOf own (p, n) := ⟨hn, _, hb, 0, (BitVec.add_zero _).symm, by simpa using h⟩

/-- Element `i` of a block of elements of `n` bytes. -/
theorem partOf_elem {own : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} {n i : Nat} (hb : b ∈ own) (hn : 0 < n) (hi : n * i + n ≤ b.2) : PartOf own (off b.1 (n * i), n) := ⟨hn, b, hb, _, rfl, hi⟩

section
variable [Host] {k : Nat} {c : Call} {own rs : List (BitVec 64 × Nat)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st2 : MachineState} {lf : Leaf}

/-- **A walk over the frame.** -/
theorem walkL {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {vs : List (BitVec 64)} (hE : AtEntry c) (hp : Placed balanceCode k) (hS : 2464 ≤ c.S) (hb : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i))
    (hr : RegsAt ((levTmpl i regs words ret).envAt k (pG c.m0 vs) st.data) st.data regs) (hw : WordsAt c [] ((levTmpl i regs words ret).envAt k (pG c.m0 vs) st.data) st.data.dmem words) :
    Walk k c own σ' lines [] (levTmpl i regs words ret) (pG c.m0 vs) st where
  entry := hE
  placed := hp
  stack := hS
  body := hb
  pc := hpc
  regions := rfl
  parts _ h := absurd h List.not_mem_nil
  apart := .nil
  regs := ⟨_, rfl, hr⟩
  words := hw
  aliases _ h := absurd h List.not_mem_nil
  labels _ h := absurd h List.not_mem_nil
  bounds := ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  vregs _ h := absurd h List.not_mem_nil

/-- **A walk over the frame and parts of held blocks.** -/
theorem walkR {i ret : Nat} {rsN : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)} {os : List Nat} {vs : List (BitVec 64)} (hE : AtEntry c) (hp : Placed balanceCode k) (hS : 2464 ≤ c.S)
    (hb : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i)) (hP : ∀ r ∈ regsOf c.m0 vs rsN, PartOf own r) (ha : (regsOf c.m0 vs rsN).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hr : RegsAt ((regTmpl i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data) st.data regs) (hw : WordsAt c (regsOf c.m0 vs rsN) ((regTmpl i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data) st.data.dmem words)
    (hal : ∀ p ∈ al, p.1.eval ((regTmpl i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data) = ((regTmpl i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < 2456) : Walk k c own σ' lines (regsOf c.m0 vs rsN) (regTmpl i rsN regs words ret al os) (pG c.m0 vs) st where
  entry := hE
  placed := hp
  stack := hS
  body := hb
  pc := hpc
  regions := rfl
  parts r h := .inl (hP r h)
  apart := ha
  regs := ⟨_, rfl, hr⟩
  words := hw
  aliases := hal
  labels _ h := absurd h List.not_mem_nil
  bounds := ⟨os, rfl, hos⟩
  vregs _ h := absurd h List.not_mem_nil

theorem got_part_apart (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data) {l : Label} (hl : l ∈ runtimeSyms) {r : BitVec 64 × Nat} (hr : PartOf own r) : Apart (gotAddr l) 8 r.1 r.2 := by
  have hk := hb.call
  have H := hE.home
  obtain ⟨b, hm, hw, -, -, hs⟩ := hr.sub fun b hb ↦ (ProverAsm.Whir.Open.own_live hk hb).2.1
  have h1 := ProverAsm.Whir.Open.got_own_apart hk hl hm (Nat.le_refl _) (ProverAsm.Whir.Open.own_live hk hm).2.2.2.2.1
  have h2 := (ProverAsm.Whir.Open.got_seen H hE.argGot hk hl).noWrap
  exact Fragment.apart_of_disjoint (by decide) hr.1 h2 hw fun q hq hq' ↦ not_inRange_of_apart h1 h2 (ProverAsm.Whir.Open.own_live hk hm).2.1 (hs q hq') hq

/-- **A walk that loads `l` from its GOT slot**, over the frame and parts of held blocks. -/
theorem walkG {l : Label} (hl : l ∈ runtimeSyms) {i ret : Nat} {rsN : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)} {os : List Nat} {vs : List (BitVec 64)} (hE : AtEntry c) (hp : Placed balanceCode k)
    (hS : 2464 ≤ c.S) (hb : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + i)) (hv : pG c.m0 vs 18 = gotAddr l) (hP : ∀ r ∈ regsOf c.m0 vs rsN, PartOf own r)
    (ha : (regsOf c.m0 vs rsN).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hr : RegsAt ((gotTmpl l i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data) st.data regs)
    (hw : WordsAt c ((gotAddr l, 8) :: regsOf c.m0 vs rsN) ((gotTmpl l i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data) st.data.dmem words)
    (hal : ∀ p ∈ al, p.1.eval ((gotTmpl l i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data) = ((gotTmpl l i rsN regs words ret al os).envAt k (pG c.m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < 2456) : Walk k c own σ' lines ((gotAddr l, 8) :: regsOf c.m0 vs rsN) (gotTmpl l i rsN regs words ret al os) (pG c.m0 vs) st where
  entry := hE
  placed := hp
  stack := hS
  body := hb
  pc := hpc
  regions := by
    show _ :: (pG c.m0 vs 18, 8) :: _ = _
    rw [hv]
    rfl
  parts r h := (List.mem_cons.mp h).elim (fun e ↦ .inr (.inl ⟨l, hl, e⟩)) fun h ↦ .inl (hP r h)
  apart := List.pairwise_cons.mpr ⟨fun _ hx ↦ got_part_apart hE hb hl (hP _ hx), ha⟩
  regs := ⟨_, rfl, hr⟩
  words := by
    refine ⟨⟨rfl, Nat.le_refl 8, Nat.le_add_left _ _, ?_⟩, hw⟩
    have := ((ProverAsm.Whir.Open.got_at hb.call).1 l hl).1
    show WordAt _ (off (gotAddr l) 0) 8 ((Sym.label l).eval _).toNat
    rw [show off (gotAddr l) 0 = gotAddr l from BitVec.add_zero _]
    simp only [Sym.eval]
    exact this
  aliases := hal
  labels p hp := by
    obtain rfl := List.mem_singleton.mp hp
    show (((regsOf c.m0 vs ((17, 2536) :: (18, 8) :: rsN))[1]?).map (·.1)).getD 0 = _
    show pG c.m0 vs 18 = _
    rw [hv]
    rfl
  bounds := ⟨os, rfl, hos⟩
  vregs _ h := absurd h List.not_mem_nil

theorem Walk.noWrap (W : Walk k c own σ' lines rs A g st) : ∀ b ∈ own, NoWrap b.1 b.2 := fun _ hb ↦ (ProverAsm.Whir.Open.own_live W.body.call hb).2.1

theorem Walk.seen (W : Walk k c own σ' lines rs A g st) : ∀ r ∈ rs, ProverAsm.Whir.Open.Seen c.S c.m0 64 st.data.dmem r := fun r hr ↦ by
  have hk := W.body.call
  rcases W.parts r hr with ⟨h0, b, hb, o, e, ho⟩ | ⟨l, hl, rfl⟩ | h
  · have h := (ProverAsm.Whir.Open.own_seen W.entry.home W.entry.args hk hb (Nat.le_refl _) (ProverAsm.Whir.Open.own_live hk hb).2.2.2.2.1).part ho h0
    rw [← e] at h
    exact h
  · exact ProverAsm.Whir.Open.got_seen W.entry.home W.entry.argGot hk hl
  · exact h

theorem Walk.at_region (W : Walk k c own σ' lines rs A g st) {i : Nat} : (A.regions g)[i + 1]? = rs[i]? := by rw [W.regions]; rfl

theorem Walk.base0 (W : Walk k c own σ' lines rs A g st) {d : MachineData} : (A.envAt k g d).base 0 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := by
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [W.regions]
  rfl

/-- The address of a region. -/
theorem Walk.base (W : Walk k c own σ' lines rs A g st) {d : MachineData} {i : Nat} : (A.envAt k g d).base (i + 1) = (rs.getD i (0, 0)).1 := by
  show (((A.regions g)[i + 1]?).map (·.1)).getD 0 = _
  rw [W.at_region, List.getD_eq_getElem?_getD]
  cases rs[i]? <;> rfl

theorem Walk.adr_eq (W : Walk k c own σ' lines rs A g st) {d : MachineData} : ∀ {r o : Nat}, 8 ≤ o + 8 * r → (A.envAt k g d).base r + BitVec.ofNat 64 o = adr c rs r o
  | 0, o, ho => by
    obtain ⟨x, rfl⟩ : ∃ x, o = x + 8 := ⟨o - 8, by omega⟩
    rw [W.base0]
    exact ProverAsm.Whir.Open.frame_slot (n := 64) x
  | r + 1, o, _ => by rw [W.base]; rfl

/-- A pointer to the frame. -/
theorem Walk.frP (W : Walk k c own σ' lines rs A g st) {d : MachineData} (o : Nat) : (frP o).eval (A.envAt k g d) = bf c.m0 o := by
  show (A.envAt k g d).base 0 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = _
  rw [BitVec.ofInt_natCast]
  exact W.adr_eq (r := 0) (by omega)

/-- A pointer to a region. -/
theorem Walk.ptr (W : Walk k c own σ' lines rs A g st) {d : MachineData} {i o : Nat} : (Sym.ptr (i + 1) (o : Int)).eval (A.envAt k g d) = off (rs.getD i (0, 0)).1 o := by
  show (A.envAt k g d).base (i + 1) + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast, W.base]

theorem Walk.ptr0 (W : Walk k c own σ' lines rs A g st) {d : MachineData} {i : Nat} : (Sym.ptr (i + 1) 0).eval (A.envAt k g d) = (rs.getD i (0, 0)).1 := (W.ptr (i := i) (o := 0)).trans (BitVec.add_zero _)

/-- **The walk**, each leaf as its check says. -/
theorem Walk.go (W : Walk k c own σ' lines rs A g st) {cs : List Nat} {p : Leaf → Bool} (hok : walkOk cs A p = true) (hs : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ lf st2, p lf = true → lf.Holds (A.envAt k g st.data) k st2 → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := W.entry.home
  obtain ⟨lv, hrun, hlv⟩ := walkOk_run hok
  have hwf := ProverAsm.Whir.Open.tmpl_wf (k := k) H W.entry.args (F := 2456) W.stack (W.body.fmap W.entry W.stack) W.regions W.seen W.apart
  obtain ⟨ps, hr, hps⟩ := W.regs
  refine walk_step W.placed hrun W.pc hwf (Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) W.labels W.aliases W.vregs fun p hp ↦ ?_) (allOf_of_forall fun lf hlf ↦ retOk_of (hlv lf hlf).1) hs
    (allOf_of_forall fun lf hlf st2 hl hs2 ↦ cont lf st2 (hlv lf hlf).2 hl hs2)
  · rw [hr] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine W.body.call.rsp.trans ?_
      show _ = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8
      rw [W.base0]
      generalize rspOf c.m0 = x
      bv_omega
    · exact regsAt_mem hps p hp
  · obtain ⟨r1, r2, -, r3⟩ := wordsAt_mem W.words w hw
    have := known_word r3 (i := j) (by omega)
    rw [← W.adr_eq (d := st.data) r2, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact this
  · obtain ⟨os, e, ho⟩ := W.bounds
    rw [e] at hp
    obtain ⟨o, h1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h2, h3⟩ := ho o h1
    have h16 := H.align
    have hS := W.stack
    have hr := H.rsp
    refine ProverAsm.Bus.X64.LayoutOf.Fn.align_ok (e := 4) (W.base0 (d := st.data)) (by decide) ?_
    show (rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) + BitVec.ofNat 64 (o + 8)).toNat % 2 ^ 4 = 0
    have e1 : (rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) + BitVec.ofNat 64 (o + 8)) = ProverAsm.Whir.Rec.Kit.slot c.m0 2456 o := ProverAsm.Whir.Open.frame_slot (n := 64) o
    rw [e1, H.slot_nat W.entry.args.wrap (by omega) (by omega)]
    omega

/-- **What a leaf leaves** outside the regions `wr` that it writes. -/
theorem Walk.leaf (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {o δ : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + δ = 8) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin lf.S lim = true) {wr : List (BitVec 64 × Nat)} (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ 2456) ∨ ∃ i r, p.1 = i + 1 ∧ rs[i]? = some r ∧ p.2.2 ≤ r.2 ∧ r ∈ wr ∧ PartOf own r) :
    Body c σ' lines own δ st2.data ∧ FrSame c.m0 2456 (2456 + 8 + 64) (frOf lim) st.data.dmem st2.data.dmem ∧ ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRegions wr q → st2.data.dmem.get? q = st.data.dmem.get? q := by
  have H := W.entry.home
  have hk := W.body.call
  obtain ⟨b1, b2, b3⟩ := ProverAsm.Whir.Open.tmpl_leaf (f' := 2456 + δ) H W.entry.args hk (by decide) W.stack W.regions W.seen W.apart hl hsp (by omega) hw fun p hp ↦ (hlim p hp).imp_right fun ⟨i, r, e, h1, h2, h3, h4⟩ ↦
    ⟨by omega, fun x n hx ↦ by
      rw [e, W.at_region, h1] at hx
      obtain rfl := Option.some.inj hx
      obtain ⟨b, hb, -, -, -, hs⟩ := h4.sub W.noWrap
      exact ⟨h2, fun q hq ↦ .inr ⟨b, hb, hs q hq⟩⟩⟩
  have key : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRegions wr q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq hn ↦ b3 q hq fun p hp hne x n hx hin ↦ by
    rcases hlim p hp with h | ⟨i, r, e, h1, h2, h3, h4⟩
    · exact hne h.1
    · rw [e, W.at_region, h1] at hx
      obtain rfl := Option.some.inj hx
      obtain ⟨b, hb, hw', -, -, -⟩ := h4.sub W.noWrap
      exact hn ⟨_, h3, (NativeRustcX64.Sym.inRange_iff hw').mpr (by simp only at h2 hin ⊢; omega)⟩
  refine ⟨⟨b1, holeKept_trans W.body.hole fun q _ hn ↦ ?_⟩, b2, key⟩
  have hst : ¬ scratchRet c.m0 c.S q := fun hq ↦ absurd hn (not_none_of_some (hk.stk_map H hq))
  by_cases hi : ∃ p ∈ lim, ∃ i r, p.1 = i + 1 ∧ rs[i]? = some r ∧ PartOf own r ∧ InRange r.1 r.2 q
  · obtain ⟨p, hp, i, r, e, h1, h4, h5⟩ := hi
    have hs := W.seen r (List.mem_of_getElem? h1)
    exact absurd hn (not_none_of_some (mapped_in hs.map h5))
  · rw [b3 q hst fun p hp hne x n hx hin ↦ hi ?_]
    · exact hn
    · rcases hlim p hp with h | ⟨i, r, e, h1, h2, h3, h4⟩
      · exact absurd h.1 hne
      · rw [e, W.at_region, h1] at hx
        obtain rfl := Option.some.inj hx
        obtain ⟨b, hb, hw', -, -, -⟩ := h4.sub W.noWrap
        exact ⟨p, hp, i, _, e, h1, h4, (NativeRustcX64.Sym.inRange_iff hw').mpr (by simp only at h2 hin ⊢; omega)⟩

/-- **A leaf in the body** that writes only the frame. -/
theorem Walk.still (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {lim : List (Nat × Nat × Nat)} {ks : List Reg64} (h : still lim ks lf = true) (hlim : frameLim 2456 lim = true) :
    Body c σ' lines own 0 st2.data ∧ Stay c (frOf lim) ((balancePs c.m0, 288) :: own) st.data st2.data ∧ ∀ r ∈ ks, reg st2.data r = reg st.data r := by
  simp only [CutState.still, Bool.and_eq_true] at h
  obtain ⟨b1, b2, b3⟩ := W.leaf hl (o := 8) (δ := 0) (beq_iff_eq.mp h.1.1) rfl h.1.2 (wr := []) fun p hp ↦ .inl (by
    have := List.all_eq_true.mp hlim p hp
    simpa using this)
  exact ⟨b1, ⟨b2, W.body.same_off W.entry fun q hq ↦ b3 q hq fun ⟨_, hx, _⟩ ↦ absurd hx List.not_mem_nil⟩, regs_same hl h.2⟩

/-- **A leaf that calls `l`**, having written only the frame. -/
theorem Walk.calls (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {l : Label} {i : Nat} {lim : List (Nat × Nat × Nat)} {ks : List Reg64} (h : calls l i lim ks lf = true) (hlim : frameLim 2456 lim = true) :
    st2.pc = Kraken.label! l ∧ retOf st2.data = Host.addrOf (k + i) ∧ Body c σ' lines own 8 st2.data ∧ Stay c (frOf lim) ((balancePs c.m0, 288) :: own) st.data st2.data ∧ ∀ r ∈ ks, reg st2.data r = reg st.data r := by
  simp only [CutState.calls, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨b1, b2, b3⟩ := W.leaf hl (o := 0) (δ := 8) (beq_iff_eq.mp h2) rfl h3 (wr := []) fun p hp ↦ .inl (by
    have := List.all_eq_true.mp hlim p hp
    simpa using this)
  obtain ⟨p1, p2⟩ := call_pc hl (beq_iff_eq.mp h1)
  exact ⟨p1, p2, b1, ⟨b2, W.body.same_off W.entry fun q hq ↦ b3 q hq fun ⟨_, hx, _⟩ ↦ absurd hx List.not_mem_nil⟩, regs_same hl h4⟩

/-- **A leaf in the body** that writes the frame and region `j`, a part `r` of the held block `b`: the other blocks stay, and the bytes of `b` outside `r`. -/
theorem Walk.wrote (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {lim : List (Nat × Nat × Nat)} {ks : List Reg64} {j n N : Nat} {x p : BitVec 64} (h : CutState.still lim ks lf = true)
    (hlim : (lim.all fun p ↦ (Nat.beq p.1 0 && Nat.ble (p.2.2 + 40) 2456) || (Nat.beq p.1 (j + 1) && Nat.ble p.2.2 n)) = true) (hr : rs[j]? = some (x, n)) (hb : (p, N) ∈ own) {o : Nat} (h0 : 0 < n) (ho : x = off p o) (hn : o + n ≤ N) :
    Body c σ' lines own 0 st2.data ∧ (∀ keep : List (BitVec 64 × Nat), (∀ b' ∈ keep, b' ∈ own ∧ b' ≠ (p, N)) → Stay c (frOf lim) ((balancePs c.m0, 288) :: keep) st.data st2.data) ∧
      (∀ i, i < N → (i < o ∨ o + n ≤ i) → st2.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧ ∀ r ∈ ks, reg st2.data r = reg st.data r := by
  obtain ⟨r, er⟩ : ∃ r, r = (x, n) := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = (p, N) := ⟨_, rfl⟩
  rw [← er] at hr
  rw [← eb] at hb
  rw [show n = r.2 by rw [er]] at hlim h0 hn ⊢
  rw [show N = b.2 by rw [eb]] at hn ⊢
  rw [show p = b.1 by rw [eb], show (b.1, b.2) = b from rfl]
  rw [show x = r.1 by rw [er], show p = b.1 by rw [eb]] at ho
  simp only [CutState.still, Bool.and_eq_true] at h
  have hP : PartOf own r := ⟨h0, b, hb, o, ho, hn⟩
  have H := W.entry.home
  have hk := W.body.call
  obtain ⟨b1, b2, b3⟩ := W.leaf hl (o := 8) (δ := 0) (beq_iff_eq.mp h.1.1) rfl h.1.2 (wr := [r]) fun p hp ↦ by
    have := List.all_eq_true.mp hlim p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact this.imp_right fun h ↦ ⟨j, r, h.1, hr, h.2, List.mem_singleton_self _, hP⟩
  have hw := W.noWrap b hb
  have hw' := hw
  unfold NoWrap at hw'
  have e1 : r.1.toNat = b.1.toNat + o := by rw [ho]; exact toNat_add_ofNat _ _ (by omega)
  have hwr : NoWrap r.1 r.2 := by unfold NoWrap; omega
  have hsub : ∀ q, InRange r.1 r.2 q → InRange b.1 b.2 q := fun q hq ↦ by
    have := (NativeRustcX64.Sym.inRange_iff hwr).mp hq
    exact (NativeRustcX64.Sym.inRange_iff hw).mpr (by omega)
  refine ⟨b1, fun keep hkeep ↦ ⟨b2, fun b' hb' q hq ↦ b3 q (fun hst ↦ ?_) fun ⟨r', hr', hin⟩ ↦ ?_⟩, fun i hi hio ↦ b3 _ (fun hst ↦ hk.own_stk H hb (inRange_lt' hi) hst) fun ⟨r', hr', hin⟩ ↦ ?_, regs_same hl h.2⟩
  · rcases List.mem_cons.mp hb' with rfl | hb'
    · exact H.stk_blocks hst ⟨_, List.mem_cons_self, hq⟩
    · exact hk.own_stk H (hkeep b' hb').1 hq hst
  · obtain rfl := List.mem_singleton.mp hr'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hk.own_ps H hb (hsub q hin) hq
    · exact (hkeep b' hb').2 (ProverAsm.Whir.Open.own_eq hk (hkeep b' hb').1 hb hq (hsub q hin))
  · obtain rfl := List.mem_singleton.mp hr'
    have h1 := (NativeRustcX64.Sym.inRange_iff hwr).mp hin
    have h2 : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    omega

/-- **A word that the leaf leaves**, in the frame or in a region. -/
theorem Walk.word (W : Walk k c own σ' lines rs A g st) (hl : lf.Holds (A.envAt k g st.data) k st2) {r o : Nat} {v : Sym} (h : hasWord A lf.S r o v = true) (ho : 8 ≤ o + 8 * r) (hr : r ≤ rs.length) :
    WordAt st2.data.dmem (adr c rs r o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have hx : ∃ n, (A.regions g)[r]? = some ((A.envAt k g st.data).base r, n) := by
    cases r with
    | zero => exact ⟨_, by rw [W.base0, W.regions]; rfl⟩
    | succ i =>
      have hi : i < rs.length := hr
      exact ⟨rs[i].2, by rw [W.at_region, W.base, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩
  obtain ⟨n, hx⟩ := hx
  have := leaf_word hl.1 h hx
  rwa [W.adr_eq ho] at this

end

end

end ProverAsm.Bus.X64.Balance.CutState
