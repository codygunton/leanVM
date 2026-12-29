module

public import ProverAsm.Commit.X64.Rows.DedupCuts
public import ProverAsm.Commit.X64.Rows.DedupList
public import ProverAsm.Commit.X64.Rows.Window
public import ProverAsm.Commit.X64.Rows.PartsFirst
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.DedupCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword that keeps nothing: `subs.dedup()`

`dedup_run` goes from the numbers of the sub-blocks (303 or 307) to 344: the block starts with the kept numbers, and
their count is on the frame. `CapD i` is what each point knows, with the first `i` numbers read.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (add_ev)

set_option Elab.async false

@[expose] public section

/-- The numbers of the sub-blocks, one for each position. -/
def subsL (ps : List Nat) (ls : Nat) : List Nat := ps.map (· / 2 ^ ls)

theorem subsL_length {ps : List Nat} {ls : Nat} : (subsL ps ls).length = ps.length := List.length_map _

theorem subsL_getD {ps : List Nat} {ls t : Nat} : (subsL ps ls).getD t 0 = subOf ps ls t := by
  rw [subsL, List.getD_eq_getElem?_getD, List.getElem?_map]
  show _ = ps.getD t 0 / _
  rw [List.getD_eq_getElem?_getD]
  cases ps[t]? <;> simp

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env} {x : Sym} {m : Nat}

/-- A count less a literal. -/
theorem less_ev {c : Nat} (hx : x.eval env = BitVec.ofNat 64 m) (hc : c ≤ m) (hm : m < 2 ^ 64) (h0 : 0 < c) :
    (Sym.bin .add .W64 x (.lit (2 ^ 64 - c))).eval env = BitVec.ofNat 64 (m - c) := by
  show BinOp.apply .add .W64 (x.eval env) (BitVec.ofNat 64 (2 ^ 64 - c)) = _
  rw [hx, ProverX64V3Clmul.Trace.add_apply]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The address of a word of the block. -/
theorem slot_ev (hx : x.eval env = BitVec.ofNat 64 m) : (slot x).eval env = off (env.vars 24) (8 * m) :=
  addr8 (a := .var 24) (b := x) rfl hx

omit [Kraken.Labels] in
/-- That address, from an earlier word. -/
theorem off_from (b : BitVec 64) (a t : Nat) :
    off b (8 * (a + t)) = off b (8 * a) + BitVec.ofInt 64 ((8 * t : Nat) : Int) := by
  rw [BitVec.ofInt_natCast, off, off, addr_add, Nat.mul_add]

omit [Kraken.Labels] in
/-- The code's test of an even count: the low bit of a 32-bit difference. -/
theorem even_test {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    (low .W8 (BinOp.apply .and .W8 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a))
      (BitVec.ofNat 64 b)) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0)) = decide ((a - b) % 2 = 0) := by
  have key : (low .W8 (BinOp.apply .and .W8 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 a))
      (BitVec.ofNat 64 b)) (BitVec.ofNat 64 1))).toNat = (a - b) % 2 := by
    simp only [BinOp.apply, UnOp.apply, low, NativeRustcX64.Sym.ext, Width.bits, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (1 % 2 ^ 64 % 2 ^ 8 : Nat) = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← key]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

end

/-! ## What each point knows -/

section
variable [Host]

/-- **With the first `i` numbers read**: the plan, and the block. -/
def CapD (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (∀ p ∈ fixN N start deep maxG nl n ps.length, g p.1 = p.2) ∧
    PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) i) ps.length (g 24) d

/-- The count of the kept numbers. -/
abbrev keptN (ps : List Nat) (ls i : Nat) : Nat := (kept (subsL ps ls) i).length

/-- The search, at position `j`: no duplicate before it. -/
def AtDa (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps j g d ∧ (1 ≤ j ∧ j < ps.length) ∧
    kept (subsL ps (N - deep)) j = (subsL ps (N - deep)).take j ∧ g 28 = BitVec.ofNat 64 j ∧
    g 33 = off (g 24) (8 * (j - 1))

/-- The first duplicate, at position `j`. -/
def AtDb (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps (j + 1) g d ∧ (1 ≤ j ∧ j < ps.length) ∧ keptN ps (N - deep) (j + 1) = j ∧
    g 28 = BitVec.ofNat 64 j

/-- And an odd number of positions is left. -/
def AtDc (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  AtDb rt σ0 m0 N start deep maxG nl n ps j g d ∧ (j + 1 < ps.length ∧ (ps.length - j) % 2 = 0) ∧
    g 31 = BitVec.ofNat 64 (ps.length - 3) ∧ g 32 = BitVec.ofNat 64 (j - 1) ∧ g 33 = off (g 24) (8 * (j - 1))

/-- The head of the second loop, at position `i`. -/
def AtDe (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps i g d ∧ (1 ≤ i ∧ i + 2 ≤ ps.length) ∧ g 28 = BitVec.ofNat 64 i ∧
    g 29 = BitVec.ofNat 64 (keptN ps (N - deep) i) ∧ g 33 = off (g 24) (8 * i)

/-- With the number at `i` read into a register. -/
def AtDf (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps i g d ∧ (1 ≤ i ∧ i + 2 ≤ ps.length) ∧ g 28 = BitVec.ofNat 64 i ∧
    g 29 = BitVec.ofNat 64 (keptN ps (N - deep) i) ∧ g 30 = BitVec.ofNat 64 (subOf ps (N - deep) i) ∧
    g 33 = off (g 24) (8 * (keptN ps (N - deep) i - 1))

/-- With the number at `i` done. -/
def AtDg (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps (i + 1) g d ∧ i + 2 ≤ ps.length ∧ g 28 = BitVec.ofNat 64 i ∧
    g 29 = BitVec.ofNat 64 (keptN ps (N - deep) (i + 1)) ∧ g 33 = off (g 24) (8 * i)

/-- And the number at `i + 1` read. -/
def AtDh (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps (i + 1) g d ∧ i + 2 ≤ ps.length ∧ g 28 = BitVec.ofNat 64 i ∧
    g 29 = BitVec.ofNat 64 (keptN ps (N - deep) (i + 1)) ∧ g 30 = BitVec.ofNat 64 (subOf ps (N - deep) (i + 1)) ∧
    g 33 = off (g 24) (8 * (keptN ps (N - deep) (i + 1) - 1))

/-- **The end**: the kept numbers are the first of the block. -/
def AtDz (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  CapD rt σ0 m0 N start deep maxG nl n ps ps.length g d ∧ g 29 = BitVec.ofNat 64 (keptN ps (N - deep) ps.length)

/-- The goal: at 344. -/
abbrev Deduped (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat)
    (ps : List Nat) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dZ (AtDz rt σ0 m0 N start deep maxG nl n ps) g st (rtRel σ0.own)

variable {k : Nat} {rt : Runtime} {S N start deep maxG nl n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {msg : List K} {ps : List Nat} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {i j : Nat}

theorem PlacesF.congr {cnt : Nat} {f f' : Nat → Nat} {p : BitVec 64} {d : MachineData}
    (h : PlacesF rt σ0 m0 cnt f cnt p d) (he : ∀ t < cnt, f' t = f t) : PlacesF rt σ0 m0 cnt f' cnt p d :=
  ⟨h.1, fun t ht => by rw [he t ht]; exact h.2 t ht⟩

/-- The block's words are words. -/
theorem buf_lt (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (i : Nat) :
    ∀ t < ps.length, bufF (subsL ps (N - deep)) i t < 2 ^ 64 := fun t _ =>
  bufF_lt (by decide) (fun y hy => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hq
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hW.pos u hu).1) t

omit [Host] in
/-- The kept numbers' count, and the last of them, in the block. -/
theorem kept_at (h1 : 1 ≤ i) (hi : i ≤ ps.length) : 1 ≤ keptN ps (N - deep) i ∧ keptN ps (N - deep) i ≤ i ∧
    bufF (subsL ps (N - deep)) i (keptN ps (N - deep) i - 1) = subOf ps (N - deep) (i - 1) := by
  have hl := subsL_length (ps := ps) (ls := N - deep)
  obtain ⟨h2, h3, -⟩ := kept_facts (ys := subsL ps (N - deep)) i h1 (by omega)
  exact ⟨h2, h3, (bufF_last h1 (by omega)).trans subsL_getD⟩

/-- **A leaf that writes no word of the block**, from a cut with a window. -/
theorem win_same {w a i : Nat} (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hc : WinOk w c = true) (hw0 : 0 < w)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (h33 : g 33 = off (g 24) (8 * a))
    (ha : a + w ≤ ps.length)
    (hp : PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) i) ps.length (g 24) st.data) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk 7 [1] c lim = true)
    (hno : ∀ t < w, ∀ u < 8, findWrite 7 (8 * t + u) Sy.mem = none) :
    PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) i) ps.length (g 24) st1.data :=
  win_leaf hW.toArmPre hS hc hw0 hA h33 ha hp (buf_lt hW i) hm hw hl (fun _ _ _ => rfl)
    fun t ht => .inl ⟨hno t ht, rfl⟩

/-- **A leaf that writes the next kept number**, at word `b` of its window. -/
theorem win_new {w a b i : Nat} {v : Sym} (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hc : WinOk w c = true) (hw0 : 0 < w)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (h33 : g 33 = off (g 24) (8 * a))
    (ha : a + w ≤ ps.length)
    (hp : PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) i) ps.length (g 24) st.data) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk 7 [1] c lim = true) (h1 : 1 ≤ i) (hi : i < ps.length)
    (hne : subOf ps (N - deep) (i - 1) ≠ subOf ps (N - deep) i) (hb : b < w) (hab : a + b = keptN ps (N - deep) i)
    (hv : v.eval (c.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) i))
    (hyes : ∀ u < 8, findWrite 7 (8 * b + u) Sy.mem = some (v, u))
    (hno : ∀ t < w, t ≠ b → ∀ u < 8, findWrite 7 (8 * t + u) Sy.mem = none) :
    PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) (i + 1)) ps.length (g 24) st1.data := by
  have hl' := subsL_length (ps := ps) (ls := N - deep)
  have hnew := bufF_new (ys := subsL ps (N - deep)) h1 (by omega) (by rw [subsL_getD, subsL_getD]; exact hne)
  refine win_leaf hW.toArmPre hS hc hw0 hA h33 ha hp (buf_lt hW (i + 1)) hm hw hl (fun t _ h => ?_) fun t ht => ?_
  · rw [hnew, ite_eq_right (by show ¬t = keptN ps (N - deep) i; omega)]
  · by_cases he : t = b
    · subst he
      refine .inr ⟨v, hyes, ?_⟩
      rw [hnew, ite_eq_left hab, subsL_getD, hv]
    · exact .inl ⟨hno t ht he, by rw [hnew, ite_eq_right (by show ¬a + t = keptN ps (N - deep) i; omega)]⟩

omit [Host] in
/-- The count after a number that is kept, or not. -/
theorem keptN_new (h1 : 1 ≤ i) (hi : i < ps.length) (hne : subOf ps (N - deep) (i - 1) ≠ subOf ps (N - deep) i) :
    keptN ps (N - deep) (i + 1) = keptN ps (N - deep) i + 1 := by
  have hl' := subsL_length (ps := ps) (ls := N - deep)
  show (kept _ _).length = _
  rw [kept_new h1 (by omega) (by rw [subsL_getD, subsL_getD]; exact hne), List.length_append]
  rfl

omit [Host] in
theorem dup_eq (h1 : 1 ≤ i) (hi : i < ps.length) (he : subOf ps (N - deep) (i - 1) = subOf ps (N - deep) i) :
    bufF (subsL ps (N - deep)) (i + 1) = bufF (subsL ps (N - deep)) i ∧
      keptN ps (N - deep) (i + 1) = keptN ps (N - deep) i := by
  have hl' := subsL_length (ps := ps) (ls := N - deep)
  have he' : (subsL ps (N - deep)).getD (i - 1) 0 = (subsL ps (N - deep)).getD i 0 := by
    rw [subsL_getD, subsL_getD]; exact he
  exact ⟨bufF_dup h1 (by omega) he', by show (kept _ _).length = _; rw [kept_dup h1 (by omega) he']⟩

/-! ## The edges -/

/-- **To a cut without a window.** -/
theorem to_plain (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hB : Std1 B = true) (hrs : B.rs.length ≤ 7)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    (hal : B.aliases = [(.ptr 0 616, 6, 0)]) {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) :=
  to_edge hA hc hm hpc hok ht hB hd hbd hgk (al := []) hal (fun q hq => by cases hq) (fresh2_none hrs) hP

/-- The ghosts of the plan and of the block, which no edge of `dedup` sets. -/
def keepD : List Nat := [21, 22, 23, 25, 36, 38, 39, 40]

/-- **`CapD` after an edge.** -/
theorem CapD.next (h : CapD rt σ0 m0 N start deep maxG nl n ps i g st.data) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {σs : List (Nat × Sym)} (hgk : GhostsKept σs [] keepD = true)
    (h24 : gOf σs (c.envAt k g st.data) 24 = g 24)
    (hp : PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) j) ps.length (g 24) st1.data) :
    CapD rt σ0 m0 N start deep maxG nl n ps j (gOf σs (c.envAt k g st.data)) st1.data :=
  ⟨(df_leaf hm).trans h.1, fixN_of h.2.1 fun _ hj => ghostsKept_gOf hgk hj, by rw [h24]; exact hp⟩

sym_walk wS3 := run code jtD cutsD (sd 303).i (sd 303).S
sym_walk wS7 := run code jtD cutsD (sd 307).i (sd 307).S

/-- **The start**: one position alone, or the search from position 1. -/
theorem ds_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (h : FilledS k rt S σ0 m0 N start deep maxG nl n ps st) :
    Eventually (step1 Host.exe) (fun st' => Deduped k rt S σ0 m0 N start deep maxG nl n ps st' ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dA (AtDa rt σ0 m0 N start deep maxG nl n ps 1) g st'
        (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hp0 := hW1.ps0
  have hl := subsL_length (ps := ps) (ls := N - deep)
  have hk1 : kept (subsL ps (N - deep)) 1 = (subsL ps (N - deep)).take 1 := by
    rw [kept_one (by omega), take_snoc' (by omega), List.take_zero, List.nil_append]
  have hn1 : keptN ps (N - deep) 1 = 1 := by show (kept _ _).length = 1; rw [kept_one (by omega)]; rfl
  have hbuf : ∀ {p : BitVec 64} {d : MachineData}, PlacesF rt σ0 m0 ps.length (subOf ps (N - deep)) ps.length p d →
      PlacesF rt σ0 m0 ps.length (bufF (subsL ps (N - deep)) 1) ps.length p d := fun h =>
    h.congr fun t _ => (bufF_all hn1 hk1 t).trans subsL_getD
  obtain ⟨i, hi, g, hA⟩ := h
  rcases hi with rfl | ⟨rfl, h2⟩
  · have hc : Std1 (sd 303) = true := by decide +kernel
    obtain ⟨hdf, f, hpl⟩ := hA.p
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
    have e21 : (Sym.var 21).eval ((sd 303).envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wS3 ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have h1 : (SBool.cmp .eq .W64 (.var 21) (.lit 1)).eval ((sd 303).envAt k g st.data) = true := ht.1
      rw [eq_ev (n := 1) e21 rfl (by omega) (by decide), decide_eq_true_eq] at h1
      have hok : edgeOk2 [(29, .lit 1)] (sd 303) dZ 7 wS3.S0 [(0, 0, 608)] = true := by decide +kernel
      have hpl1 := hbuf (nowin_leaf hW1 hS hc (by decide) hA hpl hm (edgeOk2_within hok) (by decide +kernel))
      refine .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc hok (by decide +kernel) (by decide +kernel)
        (by decide) rfl rfl (by decide +kernel) rfl ⟨⟨(df_leaf hm).trans hdf,
          fixN_of f fun _ hj => ghostsKept_gOf (by decide +kernel) hj, ?_⟩, ?_⟩⟩)
      · rw [h1] at hpl1 ⊢; exact hpl1
      · rw [h1, hn1]; rfl
    · have h1 : (SBool.cmp .eq .W64 (.var 21) (.lit 1)).eval ((sd 303).envAt k g st.data) = false := ht.1
      rw [eq_ev (n := 1) e21 rfl (by omega) (by decide), decide_eq_false_iff_not] at h1
      have hok : edgeOk2 [(28, .lit 1), (33, .var 24)] (sd 303) dA 7 wS3.S1 [(0, 0, 608)] = true := by
        decide +kernel
      have hpl1 := hbuf (nowin_leaf hW1 hS hc (by decide) hA hpl hm (edgeOk2_within hok) (by decide +kernel))
      have h33 : g 24 = off (g 24) (8 * (1 - 1)) := (BitVec.add_zero _).symm
      exact .done _ (.inr ⟨_, to_win hW1 hS hA hc hm (B := dA) hpc hok (by decide +kernel) (w := 2)
        (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := 1 - 1) h33 (fun q hq => by
          obtain rfl := List.mem_singleton.mp hq
          exact ⟨rfl, (slot_ev (m := 1) rfl).trans (off_from (g 24) 0 1)⟩) (by omega) hpl1
        ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun _ hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩,
          ⟨Nat.le_refl _, by omega⟩, hk1, rfl, h33⟩⟩)
  · have hc : Std1 (sd 307) = true := by decide +kernel
    obtain ⟨hdf, f, hpl⟩ := hA.p
    refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wS7 ⟨trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    have hok : edgeOk2 [(28, .lit 1), (33, .var 24)] (sd 307) dA 7 wS7.S0 [] = true := by decide +kernel
    have hpl1 := hbuf (nowin_leaf hW1 hS hc (by decide) hA hpl hm (edgeOk2_within hok) (by decide +kernel))
    have h33 : g 24 = off (g 24) (8 * (1 - 1)) := (BitVec.add_zero _).symm
    exact .done _ (.inr ⟨_, to_win hW1 hS hA hc hm (B := dA) hpc hok (by decide +kernel) (w := 2)
      (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := 1 - 1) h33 (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev (m := 1) rfl).trans (off_from (g 24) 0 1)⟩) (by omega) hpl1
      ⟨⟨(df_leaf hm).trans hdf, fixN_of f fun _ hj => ghostsKept_gOf (by decide +kernel) hj, hpl1⟩,
        ⟨Nat.le_refl _, by omega⟩, hk1, rfl, h33⟩⟩)

sym_walk wDa := run code jtD cutsD dA.i dA.S

/-- **The search of the first duplicate.** -/
theorem da_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ r j, j + r + 1 = ps.length → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dA (AtDa rt σ0 m0 N start deep maxG nl n ps j) g st
        (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => Deduped k rt S σ0 m0 N start deep maxG nl n ps st' ∨
        ∃ j g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dB (AtDb rt σ0 m0 N start deep maxG nl n ps j) g st'
          (rtRel σ0.own)) st
  | r, j, hr, g, st, hA => by
    have hW1 := hW.toArmPre
    have hcl := hW1.cnt_lt
    have hl := subsL_length (ps := ps) (ls := N - deep)
    have hw : WinOk 2 dA = true := by decide +kernel
    have hc := (WinOk.std hw).1
    obtain ⟨hD, ⟨hj1, hjlt⟩, hk, h28, h33⟩ := hA.p
    obtain ⟨-, f, hpl⟩ := id hD
    have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
    have e21 : (Sym.var 21).eval (dA.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (dA.envAt k g st.data) = BitVec.ofNat 64 (j + 1) :=
      add_ev (env := dA.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := j) (n := 1) h28 rfl
    have hkn : keptN ps (N - deep) j = j := by show (kept _ _).length = j; rw [hk, List.length_take]; omega
    have hall : ∀ t, bufF (subsL ps (N - deep)) j t = subOf ps (N - deep) t := fun t =>
      (bufF_all hkn hk t).trans subsL_getD
    have l1 : (Sym.load 7 8 8).eval (dA.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) j) := by
      have h := win_load (k := k) hw h33 hpl (t := 1) (by omega)
      rw [hall, Nat.sub_add_cancel hj1] at h
      exact h
    have l0 : (Sym.load 7 0 8).eval (dA.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) (j - 1)) := by
      have h := win_load (k := k) hw h33 hpl (t := 0) (by omega)
      rw [hall, Nat.add_zero] at h
      exact h
    have hb0 := sub_lt hW (j - 1) (by omega)
    have hb1 := sub_lt hW j hjlt
    refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDa ⟨trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
    · have he : (SBool.cmp .eq .W64 (.load 7 8 8) (.load 7 0 8)).eval (dA.envAt k g st.data) = true := ht.1
      rw [eq_ev l1 l0 hb1 hb0, decide_eq_true_eq] at he
      obtain ⟨d1, d2⟩ := dup_eq hj1 hjlt he.symm
      have hok : edgeOk2 [] dA dB 7 wDa.S0 [] = true := by decide +kernel
      have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
        (by decide +kernel)
      exact .done _ (.inr ⟨j, _, to_plain hA hc hm (B := dB) hpc hok (by decide +kernel) (by decide +kernel)
        (by decide) rfl rfl (by decide +kernel) rfl
        ⟨hD.next hm (by decide +kernel) rfl (by rw [d1]; exact hpl1), ⟨hj1, hjlt⟩, by rw [d2, hkn], h28⟩⟩)
    · have hne : (SBool.cmp .eq .W64 (.load 7 8 8) (.load 7 0 8)).eval (dA.envAt k g st.data) = false := ht.2.1
      rw [eq_ev l1 l0 hb1 hb0, decide_eq_false_iff_not] at hne
      have hgo : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (dA.envAt k g st.data)) =
          true := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hgo
      have hk' : kept (subsL ps (N - deep)) (j + 1) = (subsL ps (N - deep)).take (j + 1) := by
        rw [kept_new hj1 (by omega) (by rw [subsL_getD, subsL_getD]; exact fun h => hne h.symm), hk,
          take_snoc' (by omega)]
      have hkn' : keptN ps (N - deep) (j + 1) = j + 1 := by
        show (kept _ _).length = _; rw [hk', List.length_take]; omega
      have hok : edgeOk2 [(28, .bin .add .W64 (.var 28) (.lit 1)), (33, slot (.var 28))] dA dA 7 wDa.S1 [] = true := by
        decide +kernel
      have hpl1 := (win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
        (by decide +kernel)).congr fun t _ => (bufF_all hkn' hk' t).trans (subsL_getD.trans (hall t).symm)
      have h33' : (slot (.var 28)).eval (dA.envAt k g st.data) = off (g 24) (8 * (j + 1 - 1)) := slot_ev h28
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        exact da_run hp hW hS r (j + 1) (by omega) _ _ (to_win hW1 hS hA hc hm (B := dA) hpc hok (by decide +kernel)
          (w := 2) hw (by decide) rfl rfl (by decide +kernel) rfl (a := j + 1 - 1) h33' (fun q hq => by
            obtain rfl := List.mem_singleton.mp hq
            exact ⟨rfl, (slot_ev e28).trans (off_from (g 24) j 1)⟩) (by omega) hpl1
          ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨by omega, by omega⟩, hk', e28, h33'⟩)
    · have hne : (SBool.cmp .eq .W64 (.load 7 8 8) (.load 7 0 8)).eval (dA.envAt k g st.data) = false := ht.2.1
      rw [eq_ev l1 l0 hb1 hb0, decide_eq_false_iff_not] at hne
      have hgo : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (dA.envAt k g st.data)) =
          false := ht.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at hgo
      have hk' : kept (subsL ps (N - deep)) (j + 1) = (subsL ps (N - deep)).take (j + 1) := by
        rw [kept_new hj1 (by omega) (by rw [subsL_getD, subsL_getD]; exact fun h => hne h.symm), hk,
          take_snoc' (by omega)]
      have hkn' : keptN ps (N - deep) (j + 1) = j + 1 := by
        show (kept _ _).length = _; rw [hk', List.length_take]; omega
      have hok : edgeOk2 [(29, .var 21)] dA dZ 7 wDa.S2 [(0, 0, 608)] = true := by decide +kernel
      have hpl1 := (win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
        (by decide +kernel)).congr fun t _ => (bufF_all hkn' hk' t).trans (subsL_getD.trans (hall t).symm)
      exact .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc hok (by decide +kernel) (by decide +kernel)
        (by decide) rfl rfl (by decide +kernel) rfl
        ⟨hD.next hm (by decide +kernel) rfl (by
          rw [show bufF (subsL ps (N - deep)) ps.length = bufF (subsL ps (N - deep)) (j + 1) by rw [hgo]]
          exact hpl1), by
          rw [show keptN ps (N - deep) ps.length = ps.length by rw [hgo]; exact hkn']
          exact h21⟩⟩)

sym_walk wDb := run code jtD cutsD dB.i dB.S

/-- **The first duplicate**: the end, the second loop, or one number alone before it. -/
theorem db_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dB (AtDb rt σ0 m0 N start deep maxG nl n ps j) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped k rt S σ0 m0 N start deep maxG nl n ps st' ∨
      (∃ i g, (ps.length - i) % 2 = 0 ∧ At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE
        (AtDe rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dC (AtDc rt σ0 m0 N start deep maxG nl n ps j) g st'
        (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hc : Std1 dB = true := by decide +kernel
  obtain ⟨hD, ⟨hj1, hjlt⟩, hkn, h28⟩ := hA.p
  obtain ⟨-, f, hpl⟩ := id hD
  have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
  have e21 : (Sym.var 21).eval (dB.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (dB.envAt k g st.data) = BitVec.ofNat 64 (j + 1) :=
    add_ev (env := dB.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := j) (n := 1) h28 rfl
  have e1 : (Sym.bin .add .W64 (.var 28) (.lit 18446744073709551615)).eval (dB.envAt k g st.data) =
      BitVec.ofNat 64 (j - 1) := less_ev (c := 1) (x := .var 28) h28 hj1 (by omega) (by decide)
  have hrun : (!(SBool.cmp .ult .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.var 21)).eval (dB.envAt k g st.data)) =
      false → j + 1 < ps.length := fun h => by
    rwa [ult_ev e28 e21 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at h
  have e3 : j + 1 < ps.length → (Sym.bin .add .W64 (.var 21) (.lit 18446744073709551613)).eval
      (dB.envAt k g st.data) = BitVec.ofNat 64 (ps.length - 3) := fun h =>
    less_ev (c := 3) (x := .var 21) h21 (by omega) (by omega) (by decide)
  have hev : (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.un .trunc .W32 (.var 21))
      (.bin .add .W64 (.var 28) (.lit 18446744073709551615))) (.lit 1)) (.lit 0)).eval (dB.envAt k g st.data) =
      decide ((ps.length - (j - 1)) % 2 = 0) := by
    show (low .W8 (BinOp.apply .and .W8 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (g 21))
      ((Sym.bin .add .W64 (.var 28) (.lit 18446744073709551615)).eval (dB.envAt k g st.data))) (BitVec.ofNat 64 1)) ==
        low .W8 (BitVec.ofNat 64 0)) = _
    rw [e1, h21]
    exact even_test (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDb ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
    fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have h : (!(SBool.cmp .ult .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.var 21)).eval (dB.envAt k g st.data)) =
        true := ht.1
    rw [ult_ev e28 e21 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at h
    have hend : ps.length = j + 1 := by omega
    have hok : edgeOk2 [(29, .var 28)] dB dZ 7 wDb.S0 [(0, 0, 608)] = true := by decide +kernel
    have hpl1 := nowin_leaf hW1 hS hc (by decide) hA hpl hm (edgeOk2_within hok) (by decide +kernel)
    exact .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc hok (by decide +kernel) (by decide +kernel)
      (by decide) rfl rfl (by decide +kernel) rfl
      ⟨hD.next hm (by decide +kernel) rfl (by
        rw [show bufF (subsL ps (N - deep)) ps.length = bufF (subsL ps (N - deep)) (j + 1) by rw [hend]]
        exact hpl1), by
        rw [show keptN ps (N - deep) ps.length = j by rw [hend]; exact hkn]
        exact h28⟩⟩)
  · have h1 := hrun ht.2.2.1
    have h2 := hev.symm.trans ht.2.1
    rw [decide_eq_true_eq] at h2
    have hok : edgeOk2 [(28, .bin .add .W64 (.var 28) (.lit 1)), (29, .var 28),
        (33, slot (.bin .add .W64 (.var 28) (.lit 1)))] dB dE 7 wDb.S1 [(0, 0, 608)] = true := by decide +kernel
    have hpl1 := nowin_leaf hW1 hS hc (by decide) hA hpl hm (edgeOk2_within hok) (by decide +kernel)
    have h33 := slot_ev (env := dB.envAt k g st.data) e28
    exact .done _ (.inr (.inl ⟨j + 1, _, by omega, to_win hW1 hS hA hc hm (B := dE) hpc hok (by decide +kernel)
      (w := 2) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := j + 1) h33 (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev e28).trans (off_from (g 24) (j + 1) 0)⟩) (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨by omega, by omega⟩, e28, by rw [hkn]; exact h28, h33⟩⟩))
  · have h1 := hrun ht.2.2.1
    have h2 := hev.symm.trans ht.2.1
    rw [decide_eq_true_eq] at h2
    have h : (!(SBool.cmp .eq .W64 (.bin .add .W64 (.var 21) (.lit 18446744073709551613))
        (.bin .add .W64 (.var 28) (.lit 18446744073709551615))).eval (dB.envAt k g st.data)) = false := ht.1
    rw [eq_ev (e3 h1) e1 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at h
    omega
  · have h1 := hrun ht.2.1
    have h2 := hev.symm.trans ht.1
    rw [decide_eq_false_iff_not] at h2
    have hok : edgeOk2 [(31, .bin .add .W64 (.var 21) (.lit 18446744073709551613)),
        (32, .bin .add .W64 (.var 28) (.lit 18446744073709551615)),
        (33, slot (.bin .add .W64 (.var 28) (.lit 18446744073709551615)))] dB dC 7 wDb.S2 [(0, 0, 608)] = true := by
      decide +kernel
    have hpl1 := nowin_leaf hW1 hS hc (by decide) hA hpl hm (edgeOk2_within hok) (by decide +kernel)
    have h33 := slot_ev (env := dB.envAt k g st.data) e1
    exact .done _ (.inr (.inr ⟨_, to_win hW1 hS hA hc hm (B := dC) hpc hok (by decide +kernel) (w := 3)
      (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := j - 1) h33 (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · refine ⟨rfl, (slot_ev e28).trans ?_⟩
          rw [show j + 1 = j - 1 + 2 by omega]
          exact off_from (g 24) (j - 1) 2
        · obtain rfl := List.mem_singleton.mp hq
          refine ⟨rfl, (slot_ev (env := dB.envAt k g st.data) (x := .var 28) h28).trans ?_⟩
          have h := off_from (g 24) (j - 1) 1
          rwa [Nat.sub_add_cancel hj1] at h) (by omega) hpl1
      ⟨⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨hj1, hjlt⟩, hkn, h28⟩, ⟨h1, by omega⟩, e3 h1, e1, h33⟩⟩))

sym_walk wDc := run code jtD cutsD dC.i dC.S

/-- **One number alone**, so that an even number is left. -/
theorem dc_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dC (AtDc rt σ0 m0 N start deep maxG nl n ps j) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped k rt S σ0 m0 N start deep maxG nl n ps st' ∨
      ∃ i g, (ps.length - i) % 2 = 0 ∧ At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE
        (AtDe rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hw : WinOk 3 dC = true := by decide +kernel
  have hc := (WinOk.std hw).1
  obtain ⟨⟨hD, ⟨hj1, hjlt⟩, hkn, h28⟩, ⟨hlt, hpar⟩, h31, h32, h33⟩ := hA.p
  obtain ⟨-, f, hpl⟩ := id hD
  obtain ⟨-, -, hlast⟩ := kept_at (ps := ps) (N := N) (deep := deep) (i := j + 1) (by omega) (by omega)
  rw [hkn, Nat.add_sub_cancel] at hlast
  have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (dC.envAt k g st.data) = BitVec.ofNat 64 (j + 1) :=
    add_ev (env := dC.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := j) (n := 1) h28 rfl
  have e2 : (Sym.bin .add .W64 (.lit 2) (.var 28)).eval (dC.envAt k g st.data) = BitVec.ofNat 64 (j + 2) := by
    have h := add_ev (env := dC.envAt k g st.data) (a := .lit 2) (b := .var 28) (m := 2) (n := j) rfl h28
    rwa [Nat.add_comm] at h
  have l2 : (Sym.load 7 16 8).eval (dC.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) (j + 1)) := by
    have h := win_load (k := k) hw h33 hpl (t := 2) (by omega)
    rw [show j - 1 + 2 = j + 1 by omega, bufF_hi (by show keptN ps (N - deep) (j + 1) ≤ _; omega), subsL_getD] at h
    exact h
  have l0 : (Sym.load 7 0 8).eval (dC.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) j) := by
    have h := win_load (k := k) hw h33 hpl (t := 0) (by omega)
    exact h.trans (congrArg (BitVec.ofNat 64) hlast)
  have hb0 := sub_lt hW j hjlt
  have hb1 := sub_lt hW (j + 1) hlt
  have hcmp : (SBool.cmp .eq .W64 (.var 31) (.var 32)).eval (dC.envAt k g st.data) =
      decide (ps.length - 3 = j - 1) := eq_ev (a := .var 31) (b := .var 32) h31 h32 (by omega) (by omega)
  have hsub : ∀ {x}, x = subOf ps (N - deep) (j + 1 - 1) ↔ x = subOf ps (N - deep) j := by
    intro x; rw [Nat.add_sub_cancel]
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDc ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
    fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have he : (SBool.cmp .eq .W64 (.load 7 16 8) (.load 7 0 8)).eval (dC.envAt k g st.data) = true := ht.2.1
    rw [eq_ev l2 l0 hb1 hb0, decide_eq_true_eq] at he
    have hgo : (!(SBool.cmp .eq .W64 (.var 31) (.var 32)).eval (dC.envAt k g st.data)) = true := ht.1
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at hgo
    obtain ⟨d1, d2⟩ := dup_eq (N := N) (deep := deep) (i := j + 1) (by omega) hlt
      (by rw [Nat.add_sub_cancel]; exact he.symm)
    have hok : edgeOk2 [(28, .bin .add .W64 (.lit 2) (.var 28)), (29, .var 28),
        (33, slot (.bin .add .W64 (.lit 2) (.var 28)))] dC dE 7 wDc.S0 [(0, 0, 608)] = true := by decide +kernel
    have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
      (by decide +kernel)
    rw [← d1] at hpl1
    have h33' := slot_ev (env := dC.envAt k g st.data) e2
    exact .done _ (.inr ⟨j + 2, _, by omega, to_win hW1 hS hA hc hm (B := dE) hpc hok (by decide +kernel)
      (w := 2) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := j + 2) h33' (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev e2).trans (off_from (g 24) (j + 2) 0)⟩) (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨by omega, by omega⟩, e2, by rw [d2, hkn]; exact h28, h33'⟩⟩)
  · have he : (SBool.cmp .eq .W64 (.load 7 16 8) (.load 7 0 8)).eval (dC.envAt k g st.data) = true := ht.2.1
    rw [eq_ev l2 l0 hb1 hb0, decide_eq_true_eq] at he
    have hgo : (!(SBool.cmp .eq .W64 (.var 31) (.var 32)).eval (dC.envAt k g st.data)) = false := ht.1
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at hgo
    have hend : ps.length = j + 1 + 1 := by omega
    obtain ⟨d1, d2⟩ := dup_eq (N := N) (deep := deep) (i := j + 1) (by omega) hlt
      (by rw [Nat.add_sub_cancel]; exact he.symm)
    have hok : edgeOk2 [(29, .var 28)] dC dZ 7 wDc.S0 [(0, 0, 608)] = true := by decide +kernel
    have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
      (by decide +kernel)
    rw [← d1] at hpl1
    exact .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc hok (by decide +kernel) (by decide +kernel)
      (by decide) rfl rfl (by decide +kernel) rfl
      ⟨hD.next hm (by decide +kernel) rfl (by
        rw [show bufF (subsL ps (N - deep)) ps.length = bufF (subsL ps (N - deep)) (j + 1 + 1) by rw [hend]]
        exact hpl1), by
        rw [show keptN ps (N - deep) ps.length = j by rw [hend, d2]; exact hkn]
        exact h28⟩⟩)
  · have hne : (SBool.cmp .eq .W64 (.load 7 16 8) (.load 7 0 8)).eval (dC.envAt k g st.data) = false := ht.2.1
    rw [eq_ev l2 l0 hb1 hb0, decide_eq_false_iff_not] at hne
    have hne' : subOf ps (N - deep) (j + 1 - 1) ≠ subOf ps (N - deep) (j + 1) := fun h => hne (hsub.mp h.symm)
    have hgo : (!(SBool.cmp .eq .W64 (.var 31) (.var 32)).eval (dC.envAt k g st.data)) = true := ht.1
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at hgo
    have hkn' := keptN_new (i := j + 1) (by omega) hlt hne'
    have hok : edgeOk2 [(28, .bin .add .W64 (.lit 2) (.var 28)), (29, .bin .add .W64 (.var 28) (.lit 1)),
        (33, slot (.bin .add .W64 (.lit 2) (.var 28)))] dC dE 7 wDc.S1 [(0, 0, 608), (7, 8, 16)] = true := by
      decide +kernel
    have hpl1 := win_new (b := 1) hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok)
      (by decide +kernel) (by omega) hlt hne' (by decide) (by rw [hkn]; omega) l2 (by decide +kernel)
      (by decide +kernel)
    have h33' := slot_ev (env := dC.envAt k g st.data) e2
    exact .done _ (.inr ⟨j + 2, _, by omega, to_win hW1 hS hA hc hm (B := dE) hpc hok (by decide +kernel)
      (w := 2) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := j + 2) h33' (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev e2).trans (off_from (g 24) (j + 2) 0)⟩) (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨by omega, by omega⟩, e2, by rw [hkn', hkn]; exact e28, h33'⟩⟩)
  · have hne : (SBool.cmp .eq .W64 (.load 7 16 8) (.load 7 0 8)).eval (dC.envAt k g st.data) = false := ht.2.1
    rw [eq_ev l2 l0 hb1 hb0, decide_eq_false_iff_not] at hne
    have hne' : subOf ps (N - deep) (j + 1 - 1) ≠ subOf ps (N - deep) (j + 1) := fun h => hne (hsub.mp h.symm)
    have hgo : (!(SBool.cmp .eq .W64 (.var 31) (.var 32)).eval (dC.envAt k g st.data)) = false := ht.1
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at hgo
    have hend : ps.length = j + 1 + 1 := by omega
    have hkn' := keptN_new (i := j + 1) (by omega) hlt hne'
    have hok : edgeOk2 [(29, .bin .add .W64 (.var 28) (.lit 1))] dC dZ 7 wDc.S1 [(0, 0, 608), (7, 8, 16)] = true := by
      decide +kernel
    have hpl1 := win_new (b := 1) hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok)
      (by decide +kernel) (by omega) hlt hne' (by decide) (by rw [hkn]; omega) l2 (by decide +kernel)
      (by decide +kernel)
    exact .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc hok (by decide +kernel) (by decide +kernel)
      (by decide) rfl rfl (by decide +kernel) rfl
      ⟨hD.next hm (by decide +kernel) rfl (by
        rw [show bufF (subsL ps (N - deep)) ps.length = bufF (subsL ps (N - deep)) (j + 1 + 1) by rw [hend]]
        exact hpl1), by
        rw [show keptN ps (N - deep) ps.length = j + 1 by rw [hend, hkn', hkn]]
        exact e28⟩⟩)

/-! ## The second loop -/

sym_walk wDe := run code jtD cutsD dE.i dE.S

/-- **The first number of a turn is read.** -/
theorem de_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE (AtDe rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dF
      (AtDf rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hw : WinOk 2 dE = true := by decide +kernel
  have hc := (WinOk.std hw).1
  obtain ⟨hD, ⟨hi1, hi2⟩, h28, h29, h33⟩ := hA.p
  obtain ⟨-, f, hpl⟩ := id hD
  obtain ⟨hk1, hk2, -⟩ := kept_at (ps := ps) (N := N) (deep := deep) (i := i) hi1 (by omega)
  have l0 : (Sym.load 7 0 8).eval (dE.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) i) := by
    have h := win_load (k := k) hw h33 hpl (t := 0) (by omega)
    exact h.trans (congrArg (BitVec.ofNat 64) ((bufF_hi hk2).trans subsL_getD))
  have e1 : (Sym.bin .add .W64 (.var 29) (.lit 18446744073709551615)).eval (dE.envAt k g st.data) =
      BitVec.ofNat 64 (keptN ps (N - deep) i - 1) := less_ev (c := 1) (x := .var 29) h29 hk1 (by omega) (by decide)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDe ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : edgeOk2 [(30, .load 7 0 8), (33, slot (.bin .add .W64 (.var 29) (.lit 18446744073709551615)))] dE dF 7
      wDe.S0 [] = true := by decide +kernel
  have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
    (by decide +kernel)
  have h33' := slot_ev (env := dE.envAt k g st.data) e1
  exact .done _ ⟨_, to_win hW1 hS hA hc hm (B := dF) hpc hok (by decide +kernel) (w := 2) (by decide +kernel)
    (by decide) rfl rfl (by decide +kernel) rfl (a := keptN ps (N - deep) i - 1) h33' (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      refine ⟨rfl, (slot_ev (env := dE.envAt k g st.data) (x := .var 29) h29).trans ?_⟩
      have h := off_from (g 24) (keptN ps (N - deep) i - 1) 1
      rwa [Nat.sub_add_cancel hk1] at h) (by omega) hpl1
    ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨hi1, hi2⟩, h28, h29, l0, h33'⟩⟩

sym_walk wDf := run code jtD cutsD dF.i dF.S

/-- **It is kept, or not.** -/
theorem df_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dF (AtDf rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ p, (p = 470 ∨ p = 477) ∧ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0)
      (Hp σ0 m0) (dG p) (AtDg rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hw : WinOk 2 dF = true := by decide +kernel
  have hc := (WinOk.std hw).1
  obtain ⟨hD, ⟨hi1, hi2⟩, h28, h29, h30, h33⟩ := hA.p
  obtain ⟨-, f, hpl⟩ := id hD
  obtain ⟨hk1, hk2, hlast⟩ := kept_at (ps := ps) (N := N) (deep := deep) (i := i) hi1 (by omega)
  have l0 : (Sym.load 7 0 8).eval (dF.envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) (i - 1)) := by
    have h := win_load (k := k) hw h33 hpl (t := 0) (by omega)
    exact h.trans (congrArg (BitVec.ofNat 64) hlast)
  have e1 : (Sym.bin .add .W64 (.var 29) (.lit 1)).eval (dF.envAt k g st.data) =
      BitVec.ofNat 64 (keptN ps (N - deep) i + 1) :=
    add_ev (env := dF.envAt k g st.data) (a := .var 29) (b := .lit 1) (n := 1) h29 rfl
  have hcmp : (SBool.cmp .eq .W64 (.var 30) (.load 7 0 8)).eval (dF.envAt k g st.data) =
      decide (subOf ps (N - deep) i = subOf ps (N - deep) (i - 1)) :=
    eq_ev (a := .var 30) h30 l0 (sub_lt hW i (by omega)) (sub_lt hW (i - 1) (by omega))
  have h33' := slot_ev (env := dF.envAt k g st.data) (x := .var 28) h28
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) wDf ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have hne : (!(SBool.cmp .eq .W64 (.var 30) (.load 7 0 8)).eval (dF.envAt k g st.data)) = true := ht.1
    rw [hcmp, Bool.not_eq_true', decide_eq_false_iff_not] at hne
    have hne' : subOf ps (N - deep) (i - 1) ≠ subOf ps (N - deep) i := fun h => hne h.symm
    have hok : edgeOk2 [(29, .bin .add .W64 (.var 29) (.lit 1)), (33, slot (.var 28))] dF (dG 477) 7 wDf.S0
        [(7, 8, 16)] = true := by decide +kernel
    have hpl1 := win_new (b := 1) hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok)
      (by decide +kernel) hi1 (by omega) hne' (by decide) (by omega) (v := .var 30) h30 (by decide +kernel)
      (by decide +kernel)
    exact .done _ ⟨477, .inr rfl, _, to_win hW1 hS hA hc hm (B := dG 477) hpc hok (by decide +kernel) (w := 2)
      (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := i) h33' (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev (env := dF.envAt k g st.data) (x := .var 28) h28).trans (off_from (g 24) i 0)⟩)
        (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, hi2, h28, by rw [keptN_new hi1 (by omega) hne']; exact e1, h33'⟩⟩
  · have he : (!(SBool.cmp .eq .W64 (.var 30) (.load 7 0 8)).eval (dF.envAt k g st.data)) = false := ht.1
    rw [hcmp, Bool.not_eq_false', decide_eq_true_eq] at he
    obtain ⟨d1, d2⟩ := dup_eq (N := N) (deep := deep) hi1 (by omega) he.symm
    have hok : edgeOk2 [(33, slot (.var 28))] dF (dG 470) 7 wDf.S1 [] = true := by decide +kernel
    have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) (by decide +kernel)
      (by decide +kernel)
    rw [← d1] at hpl1
    exact .done _ ⟨470, .inl rfl, _, to_win hW1 hS hA hc hm (B := dG 470) hpc hok (by decide +kernel) (w := 2)
      (by decide +kernel) (by decide) rfl rfl (by decide +kernel) rfl (a := i) h33' (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev (env := dF.envAt k g st.data) (x := .var 28) h28).trans (off_from (g 24) i 0)⟩)
        (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, hi2, h28, by rw [d2]; exact h29, h33'⟩⟩

sym_walk wDg0 := run code jtD cutsD (dG 470).i (dG 470).S
sym_walk wDg1 := run code jtD cutsD (dG 477).i (dG 477).S

/-- **The second number is read**, in one of the two copies `p` of the code. -/
theorem dg_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {p : Nat} {Sy : SState} (hrun : run code jtD cutsD (dG p).i (dG p).S = some [⟨[], Sy, .at (p + 1)⟩])
    (hw : WinOk 2 (dG p) = true) (hw' : WinOk 2 (dH (p + 1)) = true)
    (hok : edgeOk2 [(30, .load 7 8 8), (33, slot (.bin .add .W64 (.var 29) (.lit 18446744073709551615)))] (dG p)
      (dH (p + 1)) 7 Sy [] = true) (hno : ∀ t < 2, ∀ u < 8, findWrite 7 (8 * t + u) Sy.mem = none)
    (hl0 : LimB (dG p) [] = true ∧ WriteOk 7 [1] (dG p) [] = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (dG p) (AtDg rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (dH (p + 1))
      (AtDh rt σ0 m0 N start deep maxG nl n ps i) g st' (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hc := (WinOk.std hw).1
  obtain ⟨hD, hi2, h28, h29, h33⟩ := hA.p
  obtain ⟨-, f, hpl⟩ := id hD
  obtain ⟨hk1, hk2, -⟩ := kept_at (ps := ps) (N := N) (deep := deep) (i := i + 1) (by omega) (by omega)
  have l1 : (Sym.load 7 8 8).eval ((dG p).envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) (i + 1)) := by
    have h := win_load (k := k) hw h33 hpl (t := 1) (by omega)
    rw [bufF_hi hk2, subsL_getD] at h
    exact h
  have e1 : (Sym.bin .add .W64 (.var 29) (.lit 18446744073709551615)).eval ((dG p).envAt k g st.data) =
      BitVec.ofNat 64 (keptN ps (N - deep) (i + 1) - 1) :=
    less_ev (c := 1) (x := .var 29) h29 hk1 (by omega) (by decide)
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) hrun ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within hok) hl0.2 hno
  have h33' := slot_ev (env := (dG p).envAt k g st.data) e1
  exact .done _ ⟨_, to_win hW1 hS hA hc hm (B := dH (p + 1)) hpc hok hl0.1 (w := 2) hw'
    (by decide) rfl rfl (by decide +kernel) rfl (a := keptN ps (N - deep) (i + 1) - 1) h33' (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      refine ⟨rfl, (slot_ev (env := (dG p).envAt k g st.data) (x := .var 29) h29).trans ?_⟩
      have h := off_from (g 24) (keptN ps (N - deep) (i + 1) - 1) 1
      rwa [Nat.sub_add_cancel hk1] at h) (by omega) hpl1
    ⟨hD.next hm (by decide +kernel) rfl hpl1, hi2, h28, h29, l1, h33'⟩⟩

sym_walk wDh0 := run code jtD cutsD (dH 471).i (dH 471).S
sym_walk wDh1 := run code jtD cutsD (dH 478).i (dH 478).S

/-- The conditions of a turn's end: the end of the positions, and the number is the last kept one. -/
def endC : SBool := .cmp .eq .W64 (.var 21) (.bin .add .W64 (.lit 2) (.var 28))
def dupC : SBool := .cmp .eq .W64 (.var 30) (.load 7 0 8)

/-- The ghosts of the next turn. -/
def turnG (l : Sym) : List (Nat × Sym) :=
  [(28, .bin .add .W64 (.lit 2) (.var 28)), (29, l), (33, slot (.bin .add .W64 (.lit 2) (.var 28)))]

/-- **It is kept, or not, and the next turn or the end**, in one of the two copies `p` of the code. -/
theorem dh_step (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    {p : Nat} {S0 S1 : SState}
    (hrun : run code jtD cutsD (dH p).i (dH p).S = some [⟨[(endC, true), (dupC, true)], S0, .at 344⟩,
      ⟨[(endC, false), (dupC, true)], S0, .at 465⟩, ⟨[(endC, true), (dupC, false)], S1, .at 344⟩,
      ⟨[(endC, false), (dupC, false)], S1, .at 465⟩]) (hw : WinOk 2 (dH p) = true)
    (k0 : edgeOk2 [(29, .var 29)] (dH p) dZ 7 S0 [(0, 0, 608)] = true)
    (k1 : edgeOk2 (turnG (.var 29)) (dH p) dE 7 S0 [(0, 0, 608)] = true)
    (k2 : edgeOk2 [(29, .bin .add .W64 (.var 29) (.lit 1))] (dH p) dZ 7 S1 [(0, 0, 608), (7, 8, 16)] = true)
    (k3 : edgeOk2 (turnG (.bin .add .W64 (.var 29) (.lit 1))) (dH p) dE 7 S1 [(0, 0, 608), (7, 8, 16)] = true)
    (hl0 : LimB (dH p) [(0, 0, 608)] = true ∧ WriteOk 7 [1] (dH p) [(0, 0, 608)] = true)
    (hl1 : LimB (dH p) [(0, 0, 608), (7, 8, 16)] = true ∧ WriteOk 7 [1] (dH p) [(0, 0, 608), (7, 8, 16)] = true)
    (hno : ∀ t < 2, ∀ u < 8, findWrite 7 (8 * t + u) S0.mem = none)
    (hyes : ∀ u < 8, findWrite 7 (8 * 1 + u) S1.mem = some (.var 30, u))
    (hno1 : ∀ t < 2, t ≠ 1 → ∀ u < 8, findWrite 7 (8 * t + u) S1.mem = none)
    (hpar : (ps.length - i) % 2 = 0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (dH p) (AtDh rt σ0 m0 N start deep maxG nl n ps i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Deduped k rt S σ0 m0 N start deep maxG nl n ps st' ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE (AtDe rt σ0 m0 N start deep maxG nl n ps (i + 2)) g st'
        (rtRel σ0.own)) st := by
  have hW1 := hW.toArmPre
  have hcl := hW1.cnt_lt
  have hc := (WinOk.std hw).1
  obtain ⟨hD, hi2, h28, h29, h30, h33⟩ := hA.p
  obtain ⟨-, f, hpl⟩ := id hD
  have h21 : g 21 = BitVec.ofNat 64 ps.length := f (21, BitVec.ofNat 64 ps.length) (by simp [fixN])
  obtain ⟨hk1, hk2, hlast⟩ := kept_at (ps := ps) (N := N) (deep := deep) (i := i + 1) (by omega) (by omega)
  have l0 : (Sym.load 7 0 8).eval ((dH p).envAt k g st.data) = BitVec.ofNat 64 (subOf ps (N - deep) (i + 1 - 1)) := by
    have h := win_load (k := k) hw h33 hpl (t := 0) (by omega)
    exact h.trans (congrArg (BitVec.ofNat 64) hlast)
  have e2 : (Sym.bin .add .W64 (.lit 2) (.var 28)).eval ((dH p).envAt k g st.data) = BitVec.ofNat 64 (i + 2) := by
    have h := add_ev (env := (dH p).envAt k g st.data) (a := .lit 2) (b := .var 28) (m := 2) (n := i) rfl h28
    rwa [Nat.add_comm] at h
  have e1 : (Sym.bin .add .W64 (.var 29) (.lit 1)).eval ((dH p).envAt k g st.data) =
      BitVec.ofNat 64 (keptN ps (N - deep) (i + 1) + 1) :=
    add_ev (env := (dH p).envAt k g st.data) (a := .var 29) (b := .lit 1) (n := 1) h29 rfl
  have hend : endC.eval ((dH p).envAt k g st.data) = decide (ps.length = i + 2) :=
    eq_ev (a := .var 21) h21 e2 (by omega) (by omega)
  have hdup : dupC.eval ((dH p).envAt k g st.data) =
      decide (subOf ps (N - deep) (i + 1) = subOf ps (N - deep) (i + 1 - 1)) :=
    eq_ev (a := .var 30) h30 l0 (sub_lt hW (i + 1) (by omega)) (sub_lt hW (i + 1 - 1) (by omega))
  have h33' := slot_ev (env := (dH p).envAt k g st.data) e2
  refine At2.walk hp hA (cuts := cutsD) (jt := jtD) hrun ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_, fun st1 ⟨hm, ht, hpc⟩ => ?_,
    fun st1 ⟨hm, ht, hpc⟩ => ?_, trivial⟩
  · have h1 := of_decide_eq_true (hend.symm.trans ht.1)
    obtain ⟨d1, d2⟩ := dup_eq (N := N) (deep := deep) (i := i + 1) (by omega) (by omega)
      (of_decide_eq_true (hdup.symm.trans ht.2.1)).symm
    have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within k0) hl0.2 hno
    rw [← d1] at hpl1
    exact .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc k0 hl0.1 (by decide +kernel) (by decide) rfl rfl
      (by decide +kernel) rfl ⟨hD.next hm (by decide +kernel) rfl (by
        rw [show bufF (subsL ps (N - deep)) ps.length = bufF (subsL ps (N - deep)) (i + 1 + 1) by rw [h1]]
        exact hpl1), by
        rw [show keptN ps (N - deep) ps.length = keptN ps (N - deep) (i + 1) by rw [h1]; exact d2]
        exact h29⟩⟩)
  · have h1 := of_decide_eq_false (hend.symm.trans ht.1)
    obtain ⟨d1, d2⟩ := dup_eq (N := N) (deep := deep) (i := i + 1) (by omega) (by omega)
      (of_decide_eq_true (hdup.symm.trans ht.2.1)).symm
    have hpl1 := win_same hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within k1) hl0.2 hno
    rw [← d1] at hpl1
    exact .done _ (.inr ⟨_, to_win hW1 hS hA hc hm (B := dE) hpc k1 hl0.1 (w := 2) (by decide +kernel) (by decide)
      rfl rfl (by decide +kernel) rfl (a := i + 2) h33' (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev e2).trans (off_from (g 24) (i + 2) 0)⟩) (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨by omega, by omega⟩, e2, h29.trans (by rw [← d2]), h33'⟩⟩)
  · have h1 := of_decide_eq_true (hend.symm.trans ht.1)
    have hne : subOf ps (N - deep) (i + 1 - 1) ≠ subOf ps (N - deep) (i + 1) := fun h =>
      of_decide_eq_false (hdup.symm.trans ht.2.1) h.symm
    have hkn := keptN_new (i := i + 1) (by omega) (by omega) hne
    have hpl1 := win_new (b := 1) hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within k2) hl1.2 (by omega)
      (by omega) hne (by decide) (by omega) (v := .var 30) h30 hyes hno1
    exact .done _ (.inl ⟨_, to_plain hA hc hm (B := dZ) hpc k2 hl1.1 (by decide +kernel) (by decide) rfl rfl
      (by decide +kernel) rfl ⟨hD.next hm (by decide +kernel) rfl (by
        rw [show bufF (subsL ps (N - deep)) ps.length = bufF (subsL ps (N - deep)) (i + 1 + 1) by rw [h1]]
        exact hpl1), by
        rw [show keptN ps (N - deep) ps.length = keptN ps (N - deep) (i + 1) + 1 by rw [h1]; exact hkn]
        exact e1⟩⟩)
  · have h1 := of_decide_eq_false (hend.symm.trans ht.1)
    have hne : subOf ps (N - deep) (i + 1 - 1) ≠ subOf ps (N - deep) (i + 1) := fun h =>
      of_decide_eq_false (hdup.symm.trans ht.2.1) h.symm
    have hkn := keptN_new (i := i + 1) (by omega) (by omega) hne
    have hpl1 := win_new (b := 1) hW hS hw (by decide) hA h33 (by omega) hpl hm (edgeOk2_within k3) hl1.2 (by omega)
      (by omega) hne (by decide) (by omega) (v := .var 30) h30 hyes hno1
    exact .done _ (.inr ⟨_, to_win hW1 hS hA hc hm (B := dE) hpc k3 hl1.1 (w := 2) (by decide +kernel) (by decide)
      rfl rfl (by decide +kernel) rfl (a := i + 2) h33' (fun q hq => by
        obtain rfl := List.mem_singleton.mp hq
        exact ⟨rfl, (slot_ev e2).trans (off_from (g 24) (i + 2) 0)⟩) (by omega) hpl1
      ⟨hD.next hm (by decide +kernel) rfl hpl1, ⟨by omega, by omega⟩, e2, e1.trans (by rw [← hkn]), h33'⟩⟩)

/-- **The second loop.** -/
theorem de_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S) :
    ∀ m i, ps.length - i ≤ 2 * m → (ps.length - i) % 2 = 0 → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE (AtDe rt σ0 m0 N start deep maxG nl n ps i) g st
        (rtRel σ0.own) → Eventually (step1 Host.exe) (Deduped k rt S σ0 m0 N start deep maxG nl n ps) st
  | 0, i, hm, _, g, st, hA => by
    have := hA.p.2.1.2
    omega
  | m + 1, i, hm, hpar, g, st, hA => by
    have hi2 := hA.p.2.1.2
    have hnext : ∀ st, (Deduped k rt S σ0 m0 N start deep maxG nl n ps st ∨
        ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE (AtDe rt σ0 m0 N start deep maxG nl n ps (i + 2)) g st
          (rtRel σ0.own)) → Eventually (step1 Host.exe) (Deduped k rt S σ0 m0 N start deep maxG nl n ps) st :=
      fun st h => by
        rcases h with h | ⟨g, h⟩
        · exact .done _ h
        · exact de_run hp hW hS m (i + 2) (by omega) (by omega) g st h
    refine (de_step hp hW hS hA).bind fun s1 ⟨g1, h1⟩ => (df_step hp hW hS h1).bind fun s2 ⟨p, hpp, g2, h2⟩ => ?_
    rcases hpp with rfl | rfl
    · exact (dg_step hp hW hS wDg0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) h2).bind fun s3 ⟨g3, h3⟩ => (dh_step hp hW hS wDh0 (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) hpar h3).bind hnext
    · exact (dg_step hp hW hS wDg1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) h2).bind fun s3 ⟨g3, h3⟩ => (dh_step hp hW hS wDh1 (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) hpar h3).bind hnext

/-- **`subs.dedup()`**: from the numbers of the sub-blocks to 344. -/
theorem dedup_run (hp : Placed code k) (hW : Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0) (hS : 608 ≤ S)
    (h : FilledS k rt S σ0 m0 N start deep maxG nl n ps st) :
    Eventually (step1 Host.exe) (Deduped k rt S σ0 m0 N start deep maxG nl n ps) st := by
  refine (ds_step hp hW hS h).bind fun s1 h1 => ?_
  rcases h1 with h1 | ⟨g1, h1⟩
  · exact .done _ h1
  have h2 := h1.p.2.1.2
  refine (da_run hp hW hS (ps.length - 2) 1 (by omega) g1 s1 h1).bind fun s2 h2 => ?_
  rcases h2 with h2 | ⟨j, g2, h2⟩
  · exact .done _ h2
  refine (db_step hp hW hS h2).bind fun s3 h3 => ?_
  have he : ∀ i g st, (ps.length - i) % 2 = 0 → At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dE
      (AtDe rt σ0 m0 N start deep maxG nl n ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Deduped k rt S σ0 m0 N start deep maxG nl n ps) st :=
    fun i g st hpar h => de_run hp hW hS ps.length i (by omega) hpar g st h
  rcases h3 with h3 | ⟨i, g3, hpar, h3⟩ | ⟨g3, h3⟩
  · exact .done _ h3
  · exact he i g3 s3 hpar h3
  · refine (dc_step hp hW hS h3).bind fun s4 h4 => ?_
    rcases h4 with h4 | ⟨i, g4, hpar, h4⟩
    · exact .done _ h4
    · exact he i g4 s4 hpar h4

end

#guard_axioms dedup_run

end

end ProverAsm.Commit.X64.Rows
