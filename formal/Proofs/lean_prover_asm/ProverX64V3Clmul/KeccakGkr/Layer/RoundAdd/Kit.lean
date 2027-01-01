module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.State

/-!
# `Round::add`: from a walk's facts to the machine (x86-64)

`walkR`: a walk under any step relation that takes confined steps, its leaves by a check. The rest: the start
states' facts (`match_withW`, `align_eval`), values of the walks' terms, a register's lanes (`lanes_get`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift walk_dfR)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load lt_of_wordAt)

public section

/-- **A walk of the function**, its leaves by the check `ok`. -/
theorem walkR [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hp : Placed code k) (hl : Lift tr Rd Wr) {ok : Leaf → Bool} {cuts : List Nat} {i : Nat} {S : SState} {env : Env}
    (hrun : ∃ lv, run code jumps cuts i S = some lv ∧ lv.all ok = true) (hwf : env.WFRo) (hin : EnvIn Rd Wr env)
    (hret : ∀ lf, ok lf = true → lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf st', ok lf = true → Match env lf.S st'.data → CondsOk env lf.conds → lf.stop.Ok env k st' → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨lv, hw, hall⟩ := hrun
  have hall := List.all_eq_true.mp hall
  exact (walk_dfR hp hl hw hwf hin (fun lf hlf ↦ hret lf (hall lf hlf)) hpc hm).bindR fun st' ⟨lf, hlf, ⟨h1, h2, h3⟩, _⟩ ↦
    cont lf st' (hall lf hlf) h1 h2 h3

/-- The environment's own values. -/
theorem fE_regs {m : MachineData} {f : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    {vars : Nat → BitVec 64} (r : Reg64) : (fE m f rs ro ret vars).regs r = reg m r := rfl

theorem regionsOk_map : ∀ (es : List (BitVec 64 × Nat)), RegionsOk (es.map (·.2)) es
  | [] => trivial
  | (_, _) :: es => ⟨rfl, regionsOk_map es⟩

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp only [BinOp.apply, low_W64, ext_W64]
omit [Kraken.Labels] in
theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp only [BinOp.apply, low_W64, ext_W64]
omit [Kraken.Labels] in
theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp only [BinOp.apply, low_W64, ext_W64]
omit [Kraken.Labels] in
theorem and64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by simp only [BinOp.apply, low_W64, ext_W64]

theorem ixW_eval (b i : Sym) : (ixW b i).eval env = b.eval env + i.eval env * BitVec.ofNat 64 8 := by
  show BinOp.apply .add .W64 _ (BinOp.apply .mul .W64 _ (BitVec.ofNat 64 8)) = _
  rw [add64, mul64]

theorem plS_eval (b : Sym) (n : Nat) : (plS b n).eval env = b.eval env + BitVec.ofNat 64 n := by
  show BinOp.apply .add .W64 _ (BitVec.ofNat 64 n) = _
  rw [add64]

/-- A load of a word whose value is a machine word. -/
theorem load64 {r o : Nat} {x : BitVec 64} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 x.toNat) :
    env.load r o 8 = x := (eval_load h).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

theorem load_nat {r o v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v) : (env.load r o 8).toNat = v := by
  rw [eval_load h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_wordAt h)]

/-- Words known at a region's offsets. -/
theorem match_withW {r : Nat} {m : MachineData} : ∀ {ws : List (Nat × Nat)} {S : SState}, Match env S m →
    (∀ w ∈ ws, WordAt env.mem0 (env.base r + BitVec.ofNat 64 w.1) 8 w.2) → Match env (withW r ws S) m
  | [], _, h, _ => h
  | w :: ws, S, h, hw => by
    refine match_withW (ws := ws) (h.withKnownBytes (r := r) (off := w.1) (n := 8) (v := .lit w.2) fun i hi ↦ ?_)
      fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    have h' := hw w List.mem_cons_self
    have hb := WordAt.byte h' hi
    rw [addr_add] at hb
    rw [hb, Sym.byteOf]
    show some (UInt8.ofNat _) = some (UInt8.ofNat ((BitVec.ofNat 64 w.2).toNat / _))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_wordAt h'), Nat.pow_mul]

/-- An aligned base gives the alignment's bound. -/
theorem align_eval {r p : Nat} (hp : p ≤ 32) (h : (env.base r).toNat % 2 ^ p = 0) :
    ((alignFact r (2 ^ p)).1.eval env).toNat < (alignFact r (2 ^ p)).2 := by
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ p - 1))).toNat < 1
  have h1 : (2 : Nat) ^ p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp
  have h0 : 0 < (2 : Nat) ^ p := Nat.two_pow_pos p
  rw [and64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-- A word that a leaf leaves, equal to `v` by its xor form. -/
theorem xorAt_word {S : SState} {m' : MachineData} (hm : Match env S m') {r o N : Nat} {b : BitVec 64} {v : Sym}
    (hb : env.regions[r]? = some (b, N)) (hN : o + 8 ≤ N) (h : xorAtS r o v S = true) :
    WordAt m'.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
  unfold xorAtS at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rw [← XorForm.eval_eq_of_check env h.2]
    exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write hb hN (wroteAt_get h.1))
  · cases h

/-- The lanes of a vector register by `lanesAre`. -/
theorem lanes_get {S : SState} {m' : MachineData} (hm : Match env S m') {r : RegMm} {vs : List Sym} (h : lanesAre r vs S = true)
    {j : Nat} (hj : j < 8) : lane64 (m'.zmms.get512 r) j = (vs.getD j (.lit 0)).eval env := by
  unfold lanesAre at h
  split at h
  · rename_i ls hls
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hm.vregs r ls hls j (by show 64 * j < 512; omega)]
    by_cases hv : j < vs.length
    · exact XorForm.eval_eq_of_checkA env (List.all_eq_true.mp h.2 j (List.mem_range.mpr hv))
    · simp only [vlaneAt, List.getD, List.getElem?_eq_none (show ls.length ≤ j by omega), List.getElem?_eq_none (show vs.length ≤ j by omega)]
  · cases h

end

/-! ## Addresses of rows -/

theorem addr2 (b : BitVec 64) (u y w : ℕ) (h : u + y * 8 = w) :
    b + BitVec.ofNat 64 u + BitVec.ofNat 64 y * BitVec.ofNat 64 8 = b + BitVec.ofNat 64 w := by
  rw [BitVec.ofNat_mul_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat, h]

theorem addr1 (b : BitVec 64) (y w : ℕ) (h : y * 8 = w) :
    b + BitVec.ofNat 64 y * BitVec.ofNat 64 8 = b + BitVec.ofNat 64 w := by
  rw [BitVec.ofNat_mul_ofNat, h]

theorem slotV_of {d : MachineData} {o : Nat} {x fb : BitVec 64} (hr : reg d .rsp = fb)
    (h : WordAt d.dmem (fb + BitVec.ofNat 64 o) 8 x.toNat) : slotV d o = x := by
  unfold slotV
  rw [hr, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
