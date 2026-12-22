module

public import ProverAsm.Witness.X64.Glue.Announce.PreFacts
public import ProverAsm.Witness.X64.Glue.Announce.PreWalks
public import ProverAsm.Witness.X64.Glue.Announce.Run

/-!
# The prefix's run: from the start to the chain's start

The loops' invariants: at `pA` (`PA x j`) `j` placements summed in the sixteen lanes, `r` (one to sixteen) left
for the scalar loop; at `pB` (`PB x j`) `j` summed in four lanes, `s` (one to four) left; at `pC` (`PC x j`) `j`
summed in R8. Each loop runs until its share is done (`pA_run`, `pB_run`, `pC_run`), and the start reaches the
chain's start `c0` with `committed_size` in R8 (`prefix_run`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- The first `m` lanes' ghosts from 124, summed. -/
def accSum [Kraken.Labels] (g : Nat → BitVec 64) (m : Nat) : BitVec 64 := sumB ((List.range m).map fun i ↦ g (124 + i))

section
variable [Kraken.Labels]

/-- At the scalar loop's head, `j` placements summed. -/
def PC (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS x g d ∧ g 140 = x.B + BitVec.ofNat 64 (24 * j) ∧ g 141 = BitVec.ofNat 64 (x.pl.length - j) ∧ j < x.pl.length ∧
    g 142 = BitVec.ofNat 64 (psum x.pl j)

/-- At the four-loop's head, `j` placements summed, `s` left for the scalar loop. -/
def PB (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS x g d ∧ ∃ s, g 61 = x.B + BitVec.ofNat 64 (24 * j) ∧
    g 62 = BitVec.ofNat 64 (j + s) - BitVec.ofNat 64 x.pl.length ∧ g 63 = BitVec.ofNat 64 (x.pl.length - s) ∧
    1 ≤ s ∧ s ≤ 4 ∧ j + s + 4 ≤ x.pl.length ∧ (x.pl.length - s - j) % 4 = 0 ∧ accSum g 4 = BitVec.ofNat 64 (psum x.pl j)

/-- At the sixteen-loop's head, `j` placements summed, `r` left for the next loops. -/
def PA (x : Ctx) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS x g d ∧ ∃ r, g 57 = x.B + BitVec.ofNat 64 (24 * j) ∧ g 58 = BitVec.ofNat 64 (x.pl.length - j) ∧
    g 59 = BitVec.ofNat 64 r ∧ g 60 = BitVec.ofNat 64 (x.pl.length - r) ∧ 1 ≤ r ∧ r ≤ 16 ∧
    r % 16 = x.pl.length % 16 ∧ j + r + 16 ≤ x.pl.length ∧ (x.pl.length - r - j) % 16 = 0 ∧
    accSum g 16 = BitVec.ofNat 64 (psum x.pl j)

end

/-! ## Ghosts -/

theorem lookup_none {σ : List (Nat × Sym)} {i : Nat} (h : i ∉ σ.map (·.1)) : σ.lookup i = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup, show (i == q.1) = false from beq_false_of_ne h.1, ih h.2]

theorem gOf_other [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {i : Nat} (h : i ∉ σ.map (·.1)) :
    gOf σ env i = env.vars i := by
  unfold gOf sv
  rw [lookup_none h]
  rfl

theorem keys_σL (S : SState) (r : RegMm) (a : Nat) : (σL S r a).map (·.1) = [a, a + 1, a + 2, a + 3] := rfl

theorem keys_σA (S : SState) : (σA S).map (·.1) = [57, 58, 59, 60] ++ (List.range 16).map (124 + ·) := rfl

theorem keys_σB (S : SState) : (σB S).map (·.1) = [61, 62, 63, 124, 125, 126, 127] := rfl

theorem keys_σC (S : SState) : (σC S).map (·.1) = [140, 141, 142] := rfl

theorem keys_σ0 (S : SState) : (σ0 S).map (·.1) = [51] := rfl

section
variable [Kraken.Labels] {env : Env} {S : SState}

theorem gA_low {i : Nat} (hi : i < 57) : gOf (σA S) env i = env.vars i :=
  gOf_other (by
    rw [keys_σA]
    intro h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨a, -, h⟩ <;> omega)

theorem gB_low {i : Nat} (hi : i < 57) : gOf (σB S) env i = env.vars i :=
  gOf_other (by rw [keys_σB]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem gC_low {i : Nat} (hi : i < 57) : gOf (σC S) env i = env.vars i :=
  gOf_other (by rw [keys_σC]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem g0_low {i : Nat} (hi : i ≠ 51) : gOf (σ0 S) env i = env.vars i :=
  gOf_other (by rw [keys_σ0]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem gA_lane {i : Nat} (hi : i < 16) : gOf (σA S) env (124 + i) = (vl S (grpA i) (i % 4)).eval env := by
  unfold gOf sv
  interval_cases i <;> rfl

theorem gB_lane {i : Nat} (hi : i < 4) : gOf (σB S) env (124 + i) = (vl S .mm0 i).eval env := by
  unfold gOf sv
  interval_cases i <;> rfl

end

/-! ## Words -/

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

section
variable [Host] {k : Nat} {x : Ctx}

/-- The placements' count is below `2 ^ 64 / 24`. -/
theorem Ok.n_lt (hx : Ok x) : 24 * x.pl.length < 2 ^ 64 := by
  have := hx.pl_nw
  omega

theorem Ok.B_add (hx : Ok x) {j : Nat} (hj : j < x.pl.length) :
    (x.B + BitVec.ofNat 64 (24 * j)).toNat = x.B.toNat + 24 * j := by
  have := hx.pl_nw
  exact toNat_add_ofNat _ _ (by omega)

omit [Host] in
theorem add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  show (a.setWidth 64 + b.setWidth 64).setWidth 64 = _
  simp

omit [Host] in
theorem sub64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  show (a.setWidth 64 - b.setWidth 64).setWidth 64 = _
  simp

omit [Host] in
theorem mul64 (a b : BitVec 64) : BinOp.apply .mul .W64 a b = a * b := by
  show (a.setWidth 64 * b.setWidth 64).setWidth 64 = _
  simp

theorem envAt_var {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {i : Nat} :
    (Sym.var i).eval (A.envAt k g d) = g i := rfl

/-- Region 6's base at a loop's head. -/
theorem base6 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {gh sz : Nat} (h6 : A.rs[6]? = some (gh, sz)) :
    (A.envAt k g d).base 6 = g gh :=
  Env.base_eq (n := sz) (by show (A.regions g)[6]? = _; rw [Cut.regions_get, h6]; rfl)

/-! ## The scalar loop -/

/-- The scalar loop's term: placement `j`'s share. -/
theorem scalS_eval (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState} {j : Nat}
    (hA : At2 k x.m0 8 x.Out no pC (PC x j) g st) :
    scalS.eval (pC.envAt k g st.data) = BitVec.ofNat 64 (pci x.pl j) := by
  obtain ⟨-, h140, -, hjn, -⟩ := hA.p
  have hrs0 : pC.rs[0]? = some (17, 2888 + 8) := rfl
  have hd : ∀ q ∈ pC.dirty, q.1 = 0 ∧ q.2.2 ≤ 2896 := by simp [pC]
  obtain ⟨w1, w2⟩ := pl_word hx hA hrs0 hd hjn
  have hb : (pC.envAt k g st.data).base 6 = x.B + BitVec.ofNat 64 (24 * j) := by
    rw [base6 (gh := 140) (sz := 24) rfl, h140]
  have hld : ∀ {o v : Nat}, WordAt st.data.dmem (x.B + BitVec.ofNat 64 (24 * j + o)) 8 v →
      (pC.envAt k g st.data).load 6 o 1 = BitVec.ofNat 64 (v % 256) := fun {o v} h ↦ by
    rw [Env.load_of_bytesAt (n := 1) (bs := [UInt8.ofNat v]) rfl (fun i hi ↦ ?_)]
    · rw [ofBytes_natCast, BitVec.ofInt_natCast]
      show BitVec.ofNat 64 (0 * 256 + (UInt8.ofNat v).toNat) = _
      simp
    · obtain rfl : i = 0 := by simp at hi; omega
      show st.data.dmem.get? ((pC.envAt k g st.data).base 6 + BitVec.ofNat 64 o + BitVec.ofNat 64 0) = _
      have := h.byte (i := 0) (by decide)
      rw [hb, addr_add, addr_add, Nat.add_zero]
      rw [addr_add, Nat.add_zero] at this
      simpa using this
  have hpci : pci x.pl j = pc x.pl[j] := by simp [pci, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn]
  rw [hpci]
  have w1' : WordAt st.data.dmem (x.B + BitVec.ofNat 64 (24 * j + 0)) 8 (if x.pl[j].isSome then 1 else 0) := by
    rw [Nat.add_zero]; exact w1
  have h0 := hld w1'
  show (if CmpOp.apply .eq .W8 ((pC.envAt k g st.data).load 6 0 1) (BitVec.ofNat 64 0) = true then BitVec.ofNat 64 0
    else BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply (.zext .W8) .W32 ((pC.envAt k g st.data).load 6 8 1))) = _
  rcases h : x.pl[j] with _ | v
  · rw [h] at h0
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0
    have hcnd : CmpOp.apply .eq .W8 (BitVec.ofNat 64 (0 % 256)) (BitVec.ofNat 64 0) = true := by decide
    rw [h0]
    simp only [hcnd, ↓reduceIte]
    rfl
  · rw [h] at h0
    simp only [Option.isSome_some, ↓reduceIte] at h0
    have hcnd : CmpOp.apply .eq .W8 (BitVec.ofNat 64 (1 % 256)) (BitVec.ofNat 64 0) = false := by decide
    have h8 := hld (w2 v h)
    rw [h0, h8]
    simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
    rw [shl1]
    apply congrArg (BitVec.ofNat 64)
    simp only [pc]
    congr 1
    simp only [UnOp.apply, toNat_ext, BitVec.toNat_setWidth, toNat_low, BitVec.toNat_ofNat]
    have hb8 : Width.W8.bits = 8 := rfl
    have hb32 : Width.W32.bits = 32 := rfl
    simp only [hb8, hb32]
    omega

/-- **The scalar loop's body**: the next placement summed, then the loop's head again or the chain's start. -/
theorem pC_step (hp : Placed code k) (hx : Ok x) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out no pC (PC x j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 8 x.Out no pC (PC x (j + 1)) g' st') ∨
      ∃ g', At2 k x.m0 8 x.Out no c0 (P0 x) g' st') st := by
  obtain ⟨hPS, h140, h141, hjn, h142⟩ := hA.p
  have hN := hx.n_lt
  have hrs0 : pC.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨hr8, hrcx, hrax, hwi⟩ := wC_vals
  have hsc := scalS_eval hx hA
  have hsum : (rv wC.S0 .r8).eval (pC.envAt k g st.data) = BitVec.ofNat 64 (psum x.pl (j + 1)) := by
    rw [hr8]
    show BinOp.apply .add .W64 (scalS.eval _) (g 142) = _
    rw [hsc, h142, psum_succ _ hjn, add64, BitVec.ofNat_add, BitVec.add_comm]
  have hleft : (rv wC.S0 .rax).eval (pC.envAt k g st.data) = BitVec.ofNat 64 (x.pl.length - (j + 1)) := by
    rw [hrax]
    show BinOp.apply .sub .W64 (g 141) (BitVec.ofNat 64 1) = _
    rw [h141, sub64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine At2.walk hp hA wC ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨gOf (σC wC.S0) (pC.envAt k g st.data), ?_⟩),
    fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨gOf (σ0 wC.S0) (pC.envAt k g st.data), ?_⟩), trivial⟩
  · -- another placement
    have hc1 := hc.1
    have hgo : j + 1 < x.pl.length := by
      have h' : (rv wC.S0 .rax).eval (pC.envAt k g st.data) ≠ 0#64 := by
        rw [hrax]
        simpa [SBool.eval, Sym.eval, CmpOp.apply] using hc1
      rw [hleft] at h'
      by_contra hc
      exact h' (by rw [show x.pl.length - (j + 1) = 0 by omega])
    have hg : ∀ i, i < 57 → i ≠ 51 → gOf (σC wC.S0) (pC.envAt k g st.data) i = g i := fun i hi _ ↦ gC_low hi
    have h140' : gOf (σC wC.S0) (pC.envAt k g st.data) 140 = x.B + BitVec.ofNat 64 (24 * (j + 1)) := by
      show (Sym.bin .sub .W64 (rv wC.S0 .rcx) (.lit 8)).eval _ = _
      rw [hrcx]
      show BinOp.apply .sub .W64 ((pC.envAt k g st.data).base 6 + BitVec.ofInt 64 32) (BitVec.ofNat 64 8) = _
      rw [base6 (gh := 140) (sz := 24) rfl, h140, sub64, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
        show BitVec.ofNat 64 (24 * (j + 1)) = BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 24 by
          rw [← BitVec.ofNat_add]; congr 1]
      bv_omega
    refine hx.pedge6 (B := pC) (Pb := PC x (j + 1)) (qa := [(140, 24)]) hA hPS rfl (by simp [pC]) hm hpc eC0 hwi (sz := 24) (j := j + 1) (by decide) rfl rfl rfl rfl rfl
      rfl hg h140' (by omega) ⟨PS_leaf hx hA hrs0 hPS hm hwi hg, h140', ?_, hgo, ?_⟩
    · show (rv wC.S0 .rax).eval _ = _
      exact hleft
    · show (rv wC.S0 .r8).eval _ = _
      exact hsum
  · -- the last placement: the chain's start
    have hc1 := hc.1
    have hlast : j + 1 = x.pl.length := by
      have h' : (rv wC.S0 .rax).eval (pC.envAt k g st.data) = 0#64 := by
        rw [hrax]
        simpa [SBool.eval, Sym.eval, CmpOp.apply] using hc1
      rw [hleft] at h'
      have := (ofNat_eq_iff (a := x.pl.length - (j + 1)) (b := 0) (by omega) (by decide)).mp h'
      omega
    have hg : ∀ i, i < 57 → i ≠ 51 → gOf (σ0 wC.S0) (pC.envAt k g st.data) i = g i := fun i _ h ↦ g0_low h
    have hP := PS_leaf hx hA hrs0 hPS hm hwi hg
    obtain ⟨hdf, hsc', hpi, hiv, h18, h19, -, -, -, hrt⟩ := hP
    refine pedge0 (Pb := P0 x) (qa := [(140, 24)]) hA hPS rfl (by simp [pC]) hm hpc eC1 hg ⟨hdf, ⟨hsc', hpi, hiv, ?_, h18, h19⟩, hrt⟩
    show (rv wC.S0 .r8).eval _ = _
    rw [hsum, hlast, placedWords_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]

/-! ## The lanes -/

theorem eval_accL (env : Env) (m : Nat) : sumB ((accL m).map (·.eval env)) =
    sumB ((List.range m).map fun i ↦ (laneS (24 * i)).eval env) + sumB ((List.range m).map fun i ↦ env.vars (124 + i)) := by
  induction m with
  | zero => simp [accL, sumB]
  | succ m ih =>
    simp only [accL, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, sumB_append] at ih ⊢
    rw [ih]
    simp only [List.map_cons, List.map_nil, sumB, List.foldr_cons, List.foldr_nil]
    have z : ∀ a : BitVec 64, a + 0 = a := fun a ↦ by simp
    rw [z, z, z, show (Sym.var (124 + m)).eval env = env.vars (124 + m) from rfl]
    ac_rfl

theorem eval_perm {e : Sym} {m : Nat} (h : (addL 64 (nz 64 e)).isPerm (accL m) = true) (env : Env) :
    e.eval env = sumB ((accL m).map (·.eval env)) := by
  rw [← eval_nz env 64 e, eval_addL env 64]
  exact sumB_perm ((List.isPerm_iff.mp h).map _)

/-- **The lanes of `m` placements from `j`** at a cut whose region 6 is the placements from `j` on. -/
theorem lanes_sum (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ 2896) {gh sz : Nat} (h6 : A.rs[6]? = some (gh, sz)) {j m : Nat}
    (hb : g gh = x.B + BitVec.ofNat 64 (24 * j)) (hjm : j + m ≤ x.pl.length) {acc : Nat}
    (hacc : sumB ((List.range m).map fun i ↦ g (124 + i)) = BitVec.ofNat 64 acc) :
    sumB ((accL m).map (·.eval (A.envAt k g st.data))) = BitVec.ofNat 64 (((List.range m).map fun i ↦ pci x.pl (j + i)).sum + acc) := by
  rw [eval_accL]
  have e : (List.range m).map (fun i ↦ (laneS (24 * i)).eval (A.envAt k g st.data)) =
      ((List.range m).map fun i ↦ pci x.pl (j + i)).map (BitVec.ofNat 64) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact lane_at hx hA hrs hd h6 hb (by omega)
  rw [e, sumB_ofNat, show (List.range m).map (fun i ↦ (A.envAt k g st.data).vars (124 + i)) =
    (List.range m).map fun i ↦ g (124 + i) from rfl, hacc, ← BitVec.ofNat_add]

/-- `n mod 2 ^ p` (or `2 ^ p`), as `remS` computes it. -/
theorem remS_eval {env : Env} {n m p : Nat} (hn : env.vars 53 = BitVec.ofNat 64 n) (hm : m + 1 = 2 ^ p)
    (hp32 : p ≤ 32) :
    (remS m).eval env = BitVec.ofNat 64 (if n % 2 ^ p = 0 then 2 ^ p else n % 2 ^ p) := by
  have h2p : 2 ^ p ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hp32
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hlt : n % 2 ^ p < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) h2p
  have hand : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 53)) (BitVec.ofNat 64 m) =
      BitVec.ofNat 64 (n % 2 ^ p) := by
    apply BitVec.eq_of_toNat_eq
    rw [hn]
    simp only [BinOp.apply, UnOp.apply, low_ext, toNat_ext, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat]
    have hb : Width.W32.bits = 32 := rfl
    simp only [hb]
    have hm' : m % 2 ^ 64 % 2 ^ 32 = 2 ^ p - 1 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hm', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p ≤ 64)), Nat.mod_eq_of_lt (by omega : n % 2 ^ p < 2 ^ 64)]
  show (if (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 53)) (BitVec.ofNat 64 m))
    (BitVec.ofNat 64 0))) = true then BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 53)) (BitVec.ofNat 64 m)
    else BitVec.ofNat 64 (m + 1)) = _
  rw [hand]
  have hlow : ∀ v, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
    rw [toNat_low, BitVec.toNat_ofNat]
    show v % 2 ^ 64 % 2 ^ 32 = v
    omega
  by_cases h0 : n % 2 ^ p = 0
  · have : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (n % 2 ^ p)) (BitVec.ofNat 64 0) = true := by
      rw [h0]; simp [CmpOp.apply]
    rw [h0] at this ⊢
    simp only [this, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hm]
  · have : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (n % 2 ^ p)) (BitVec.ofNat 64 0) = false := by
      simp only [CmpOp.apply, beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [hlow _ hlt, hlow 0 (by decide)] at this
      exact h0 this
    simp only [this, Bool.not_false, ↓reduceIte, h0]

/-- The placements' count and address in the ghosts. -/
theorem n_ghost (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : PS x g d) :
    g 53 = BitVec.ofNat 64 x.pl.length ∧ g 52 = x.B := by
  obtain ⟨-, -, -, -, -, -, h52, h53, -⟩ := hP
  exact ⟨by rw [h53, hx.plen], h52⟩

/-- `at24 d`: the placements `24 m` bytes on, `m` in ghost `d`. -/
theorem at24_eval {env : Env} {d m : Nat} (h52 : env.vars 52 = x.B)
    (hd : env.vars d = BitVec.ofNat 64 m) :
    (at24 d).eval env = x.B + BitVec.ofNat 64 (24 * m) := by
  show BinOp.apply .add .W64 (env.vars 52) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars d)
    (BinOp.apply .mul .W64 (env.vars d) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [h52, hd, add64, mul64, add64, mul64]
  congr 1
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

end

end

end ProverAsm.Witness.X64.Glue.Announce
