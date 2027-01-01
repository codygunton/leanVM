module

public import ProverAsm.Commit.X64.Rows.PartsFirst

/-!
# `rows` of a codeword kept before its deep layers: the parts of the other runs

One turn of the loop: `hd_step` starts a run, `inr_run` finds its end, `tl_step` goes to the store of its part, or grows
the parts' block, and `psh_step` stores the part. The bounds that the code tests hold, so no panic runs.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- In the loop that finds the end of a run, `j` positions after its start `i`. -/
structure AtIn (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap i : Nat)
    (parts : List (Nat × Nat)) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  runs : Runs rt σ0 m0 N deep n ps cap i parts g d
  regs : RunG n ps m0 i g
  pos : 0 < j
  lt : i + j < ps.length
  same : ∀ t < j, keyAt ps (N - deep) (i + t) = keyAt ps (N - deep) i
  g50 : g 50 = BitVec.ofNat 64 j
  g43 : g 43 = BitVec.ofNat 64 (ps.getD (i + j - 1) 0)
  g53 : g 53 = BitVec.ofNat 64 (N - deep)
  g32 : g 32 = off (reg m0 .r9) (8 * (i + j))

/-- At the end of the run, of `r` positions. -/
structure AtTl (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap i : Nat)
    (parts : List (Nat × Nat)) (r : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  runs : Runs rt σ0 m0 N deep n ps cap i parts g d
  regs : RunG n ps m0 i g
  run : MaxRun ps (N - deep) i r
  g50 : g 50 = BitVec.ofNat 64 r

/-- The registers at the store of the part of the run of `r` positions from `i`. -/
structure PushG (n : Nat) (ps : List Nat) (m0 : MachineData) (i r : Nat) (g : Nat → BitVec 64) : Prop where
  g28 : g 28 = BitVec.ofNat 64 i
  g44 : g 44 = BitVec.ofNat 64 (ps.length - (i + r))
  g46 : g 46 = off (reg m0 .r9) (8 * i)
  g47 : g 47 = off (g 40) (8 * (n * i))
  g48 : g 48 = BitVec.ofNat 64 (n * ps.length - n * (i + r))
  g50 : g 50 = BitVec.ofNat 64 r
  g51 : g 51 = BitVec.ofNat 64 (i + r)
  g52 : g 52 = BitVec.ofNat 64 (n * r)

/-- With room for the part. -/
structure AtPsh (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap i : Nat)
    (parts : List (Nat × Nat)) (r : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  runs : Runs rt σ0 m0 N deep n ps cap i parts g d
  regs : PushG n ps m0 i r g
  run : MaxRun ps (N - deep) i r
  room : parts.length < cap
  g33 : g 33 = off (g 41) (48 * parts.length)

/-- After the growth of the parts' block, with room for the part. -/
structure AtRsv (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap i : Nat)
    (parts : List (Nat × Nat)) (r : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  runs : Runs rt σ0 m0 N deep n ps cap i parts g d
  regs : PushG n ps m0 i r g
  run : MaxRun ps (N - deep) i r
  room : parts.length < cap

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {cap i r : Nat}
  {parts : List (Nat × Nat)}

/-- **`Runs` after a leaf that writes no block.** -/
theorem Runs.leaf (h : Runs rt σ0 m0 N deep n ps cap i parts g st.data) (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk M [1] c lim = true) {g' : Nat → BitVec 64}
    (hg : ∀ j ∈ [21, 22, 23, 24, 25, 26, 36, 37, 38, 40, 41, 42, 49], g' j = g j) :
    Runs rt σ0 m0 N deep n ps cap i parts g' st1.data := by
  have e : ∀ {j}, j ∈ [21, 22, 23, 24, 25, 26, 36, 37, 38, 40, 41, 42, 49] → g' j = g j := fun hj => hg _ hj
  have h1 := h.arm.leaf hC hA hstd hno hm hw hl (g' := g') fun j hj => hg j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; tauto)
  have h40 : g' 40 = g 40 := e (by decide)
  have h41 : g' 41 = g 41 := e (by decide)
  have h24 : g' 24 = g 24 := e (by decide)
  refine ⟨by rw [partB, outB, h40, h41]; exact h1.1, (e (by decide)).trans h.tot, h.runs, ?_, h.len, h.cap0,
    (e (by decide)).trans h.g42, (e (by decide)).trans h.g49⟩
  rw [h40, h41, h24]
  refine h.at_.move fun u hu => h1.2 (partB cap g) (by simp) u ?_
  have := h.len
  dsimp only
  omega

theorem RunG.nums (h : RunG n ps m0 i g) (hW : ArmPre rt S σ0 N n ps xs w m0) :
    n * i ≤ n * ps.length ∧ n * ps.length < 2 ^ 60 ∧ i < 2 ^ 60 := by
  have h1 := h.lt
  have h2 : n * i ≤ n * ps.length := Nat.mul_le_mul_left _ (by omega)
  have h3 := hW.nums
  exact ⟨h2, by omega, by omega⟩

/-- The address of the position `j` after the first one that is left. -/
theorem RunG.addr (h : RunG n ps m0 i g) {env : Env} (hg : env.vars 46 = g 46) {b : Sym} {j : Nat}
    (hb : b.eval env = BitVec.ofNat 64 j) :
    (Sym.bin .add .W64 (.var 46) (.bin .mul .W64 b (.lit 8))).eval env = off (reg m0 .r9) (8 * (i + j)) := by
  rw [addr8 (a := .var 46) (x := g 46) hg hb, h.g46, off, off, addr_add, off, Nat.mul_add]

sym_walk wHd := run code jtQ cutsQ hd.i hd.S

/-- **The start of a run**: its last position, or the loop that finds its end. -/
theorem hd_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0) (hls : N - deep < 64)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) hd (AtHd rt σ0 m0 N deep n ps cap i parts) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ r g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) tl
        (AtTl rt σ0 m0 N deep n ps cap i parts r) g st' (rtRel σ0.own)) ∨
      ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) inr (AtIn rt σ0 m0 N deep n ps cap i parts 1) g st'
        (rtRel σ0.own)) st := by
  have hC := hW.ctx hS
  have hc : Std1 hd = true := by decide +kernel
  obtain ⟨hR, hG, h32⟩ := hA.p
  have hilt := hG.lt
  have hstd := hW.pos_std hS hc hA rfl hilt h32
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  have e44 : (Sym.var 44).eval (hd.envAt k g st.data) = BitVec.ofNat 64 (ps.length - i) := hG.g44
  have hld := hW.pos_load hS hc hA rfl hilt h32
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wHd ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have heq : (SBool.cmp .eq .W64 (.var 44) (.lit 1)).eval (hd.envAt k g st.data) = true := hc1.1
    rw [eq_ev (n := 1) e44 rfl (by omega) (by decide), decide_eq_true_eq] at heq
    have hok : edgeOk2 [(50, .lit 1)] hd tl 7 wHd.S0 [(0, 0, 608)] = true := by decide +kernel
    have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
      (g' := gOf [(50, .lit 1)] (hd.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
    exact .done _ (.inl ⟨1, _, to_edge hA hc hm (B := tl) hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
      (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
      ⟨h1, ⟨hilt, hG.g28, hG.g44, hG.g46, hG.g47, hG.g48⟩,
        ⟨by decide, by omega, fun j hj => by rw [show j = 0 by omega, Nat.add_zero], fun h => by omega⟩, rfl⟩⟩)
  · have hne : (SBool.cmp .eq .W64 (.var 44) (.lit 1)).eval (hd.envAt k g st.data) = false := hc1.1
    rw [eq_ev (n := 1) e44 rfl (by omega) (by decide), decide_eq_false_iff_not] at hne
    have hok : edgeOk2 [(32, .bin .add .W64 (.var 46) (.bin .mul .W64 (.lit 1) (.lit 8))), (43, .load 7 0 8),
        (50, .lit 1), (53, .bin .and .W32 (.var 23) (.lit 63))] hd inr 7 wHd.S1 [(0, 0, 608)] = true := by
      decide +kernel
    have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
      (g' := gOf [(32, .bin .add .W64 (.var 46) (.bin .mul .W64 (.lit 1) (.lit 8))), (43, .load 7 0 8),
        (50, .lit 1), (53, .bin .and .W32 (.var 23) (.lit 63))] (hd.envAt k g st.data))
      (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
    have e32 := hG.addr (env := hd.envAt k g st.data) rfl (b := .lit 1) (j := 1) rfl
    refine .done _ (.inr ⟨_, to_read hC hW hS hA hc hm (B := inr) hpc hok (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl rfl rfl (i := i + 1) (by omega) e32
      (hG.addr rfl (b := .var 50) (j := 1) rfl)
      ⟨h1, ⟨hilt, hG.g28, hG.g44, hG.g46, hG.g47, hG.g48⟩, by decide, by omega,
        fun j hj => by rw [show j = 0 by omega, Nat.add_zero], rfl, hld, ?_, e32⟩⟩)
    show BinOp.apply .and .W32 (g 23) (BitVec.ofNat 64 63) = _
    rw [hR.arm.g23]
    exact and63 hls

sym_walk wIn := run code jtQ cutsQ inr.i inr.S

/-- **The end of the run.** -/
theorem inr_run (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0) (hls : N - deep < 64) :
    ∀ f j, i + j + f + 1 = ps.length → ∀ g st, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) inr
      (AtIn rt σ0 m0 N deep n ps cap i parts j) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ r g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) tl
        (AtTl rt σ0 m0 N deep n ps cap i parts r) g st' (rtRel σ0.own)) st
  | f, j, hf, g, st, hA => by
    have hC := hW.ctx hS
    have hc : Std1 inr = true := by decide +kernel
    obtain ⟨hR, hG, hj0, hjlt, hsame, h50, h43, h53, h32⟩ := hA.p
    have hG' : RunG n ps m0 i g := hG
    have hilt := hG.lt
    have hstd := hW.pos_std hS hc hA rfl hjlt h32
    obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
    have e44 : (Sym.var 44).eval (inr.envAt k g st.data) = BitVec.ofNat 64 (ps.length - i) := hG.g44
    have e50 : (Sym.var 50).eval (inr.envAt k g st.data) = BitVec.ofNat 64 j := h50
    have hld := hW.pos_load hS hc hA rfl hjlt h32
    have k1 := key_ev hW (env := inr.envAt k g st.data) (a := .var 43) (b := .var 53) hls h43 h53
    have k2 := key_ev hW (env := inr.envAt k g st.data) (b := .var 53) hls hld h53
    have e51 : (Sym.bin .add .W64 (.var 50) (.lit 1)).eval (inr.envAt k g st.data) = BitVec.ofNat 64 (j + 1) :=
      add_ev (env := inr.envAt k g st.data) (a := .var 50) (b := .lit 1) (m := j) (n := 1) h50 rfl
    have hprev : keyAt ps (N - deep) (i + j - 1) = keyAt ps (N - deep) i := by
      have := hsame (j - 1) (by omega); rwa [← Nat.add_sub_assoc hj0] at this
    refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wIn ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_,
      fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
    · exact (not_above e50 e44 (by omega) (by omega) (by omega) hc1.1).elim
    · have hne : (!(SBool.cmp .eq .W64 (.bin .shr .W64 (.var 43) (.var 53))
          (.bin .shr .W64 (.load 7 0 8) (.var 53))).eval (inr.envAt k g st.data)) = true := hc1.2.1
      rw [eq_ev k1.1 k2.1 k1.2 k2.2, Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [] inr tl 7 wIn.S0 [(0, 0, 608)] = true := by decide +kernel
      have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
        (g' := gOf [] (inr.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
      exact .done _ ⟨j, _, to_edge hA hc hm (B := tl) hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
        (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
        ⟨h1, hG', ⟨hj0, by omega, hsame, fun _ h => hne (by rw [hprev, h])⟩, h50⟩⟩
    · have heq : (!(SBool.cmp .eq .W64 (.bin .shr .W64 (.var 43) (.var 53))
          (.bin .shr .W64 (.load 7 0 8) (.var 53))).eval (inr.envAt k g st.data)) = false := hc1.2.1
      rw [eq_ev k1.1 k2.1 k1.2 k2.2, Bool.not_eq_false', decide_eq_true_eq] at heq
      have hne : (!(SBool.cmp .eq .W64 (.var 44) (.bin .add .W64 (.var 50) (.lit 1))).eval (inr.envAt k g st.data)) =
          true := hc1.1
      rw [eq_ev e44 e51 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(32, .bin .add .W64 (.var 46) (.bin .mul .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.lit 8))),
          (43, .load 7 0 8), (50, .bin .add .W64 (.var 50) (.lit 1))] inr inr 7 wIn.S1 [(0, 0, 608)] = true := by
        decide +kernel
      have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
        (g' := gOf [(32, .bin .add .W64 (.var 46) (.bin .mul .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.lit 8))),
          (43, .load 7 0 8), (50, .bin .add .W64 (.var 50) (.lit 1))] (inr.envAt k g st.data))
        (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
      have e32 := hG.addr (env := inr.envAt k g st.data) rfl e51
      match f, hf with
      | 0, hf => omega
      | f + 1, hf =>
        exact inr_run hp hS hW hls f (j + 1) (by omega) _ _ (to_read hC hW hS hA hc hm (B := inr) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl rfl rfl
          (i := i + (j + 1)) (by omega) e32 (hG.addr rfl (b := .var 50) e51)
          ⟨h1, ⟨hilt, hG.g28, hG.g44, hG.g46, hG.g47, hG.g48⟩, by omega, by omega, fun t ht => by
            rcases Nat.lt_or_ge t j with h | h
            · exact hsame t h
            · obtain rfl : t = j := by omega
              rw [← heq, hprev], e51, hld, h53, e32⟩)
    · have heq : (!(SBool.cmp .eq .W64 (.bin .shr .W64 (.var 43) (.var 53))
          (.bin .shr .W64 (.load 7 0 8) (.var 53))).eval (inr.envAt k g st.data)) = false := hc1.2.1
      rw [eq_ev k1.1 k2.1 k1.2 k2.2, Bool.not_eq_false', decide_eq_true_eq] at heq
      have he : (!(SBool.cmp .eq .W64 (.var 44) (.bin .add .W64 (.var 50) (.lit 1))).eval (inr.envAt k g st.data)) =
          false := hc1.1
      rw [eq_ev e44 e51 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at he
      have hok : edgeOk2 [(50, .var 44)] inr tl 7 wIn.S2 [(0, 0, 608)] = true := by decide +kernel
      have h1 := hR.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
        (g' := gOf [(50, .var 44)] (inr.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
      exact .done _ ⟨ps.length - i, _, to_edge hA hc hm (B := tl) hpc hok (by decide +kernel) (by decide +kernel)
        rfl rfl (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
        ⟨h1, ⟨hilt, hG.g28, hG.g44, hG.g46, hG.g47, hG.g48⟩, ⟨by omega, by omega, fun t ht => by
          rcases Nat.lt_or_ge t j with h | h
          · exact hsame t h
          · obtain rfl : t = j := by omega
            rw [← heq, hprev], fun h => by omega⟩, hG.g44⟩⟩

omit [Host] in
/-- The offset of part number `m`, as the code makes it. -/
theorem part_off [Kraken.Labels] {env : Env} {m : Nat} (hm : 48 * m < 2 ^ 64) (h : env.vars 49 = BitVec.ofNat 64 m) :
    (Sym.bin .shl .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)).eval env =
      BitVec.ofNat 64 (48 * m) := by
  have h3 : (Sym.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))).eval env = BitVec.ofNat 64 (m + m * 2) :=
    add_ev (env := env) (a := .var 49) h (mul_ev (env := env) (a := .var 49) (b := .lit 2) (n := 2) h rfl)
  show BinOp.apply .shl .W64 ((Sym.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))).eval env)
    (BitVec.ofNat 64 4) = _
  rw [h3]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 4#64 = 4 from by decide, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := m + m * 2) (by omega)]
  congr 1
  omega

/-- The parts are fewer than `2^58`. -/
theorem Runs.few {d : MachineData} (h : Runs rt σ0 m0 N deep n ps cap i parts g d) : 48 * cap < 2 ^ 63 := by
  obtain ⟨σ, hrt, hl, -⟩ := h.arm.blks
  exact Nat.lt_trans (hrt.1.2.1.2.2 (partB cap g) (by rw [hl]; simp)).2.2.2.1 (by decide)

omit [Host] in
/-- The flag of an empty block, with its low byte 0. -/
theorem flag_zero (x : BitVec 64) : low .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 x 0)) = 0 := by
  have h : BitVec.setWidth 8 (x.replaceLow (0 : BitVec 8)) = 0 := setWidth_replaceLow x 0
  have e : BinOp.apply .merge .W8 x 0 = x.replaceLow (0 : BitVec 8) := rfl
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have h := congrArg BitVec.toNat h
  simp only [UnOp.apply, low, NativeRustcX64.Sym.ext, Width.bits, BitVec.toNat_setWidth] at h ⊢
  omega

/-- **To the store of the part**: its slot is in the parts' block. -/
theorem to_push (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + psh.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs c psh 7 Sy lim = true)
    (ht : LimB c lim = true) (hgk : GhostsKept σs [] keep7 = true)
    (hP : AtPsh rt σ0 m0 N deep n ps cap i parts r (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) psh (AtPsh rt σ0 m0 N deep n ps cap i parts r)
      (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  have hroom := hP.room
  have hfew := hP.runs.few
  obtain ⟨σ, -, -, hnb⟩ := hP.runs.arm.blks
  have hb := NewBlk.sub (hnb (partB cap _) List.mem_cons_self).2.2 (o := 48 * parts.length) (n' := 48)
    (by dsimp only; omega) (by decide)
  rw [show (partB cap (gOf σs (c.envAt k g st.data))).1 + BitVec.ofNat 64 (48 * parts.length) =
    gOf σs (c.envAt k g st.data) 33 from hP.g33.symm] at hb
  refine to_edge hA hc hm (B := psh) hpc hok ht (by decide +kernel) rfl rfl hgk
    (al := [(.bin .add .W64 (.var 41) (.bin .shl .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2)))
      (.lit 4)), 7, 0)]) rfl (fun q hq => ?_)
    (fresh_new hW hS (gr := 33) (z := 48) (by decide) (by decide +kernel) rfl rfl
      ((fix7 hA hc).kept fun j hj => ghostsKept_gOf hgk hj) hb) hP
  obtain rfl := List.mem_singleton.mp hq
  show BinOp.apply .add .W64 (gOf σs (c.envAt k g st.data) 41) ((Sym.bin .shl .W64 (.bin .add .W64 (.var 49)
    (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4)).eval (psh.envAt k (gOf σs (c.envAt k g st.data)) st1.data)) =
      gOf σs (c.envAt k g st.data) 33 + BitVec.ofInt 64 0
  rw [part_off (m := parts.length) (by omega) hP.runs.g49, ProverX64V3Clmul.Trace.add_apply, hP.g33]
  exact (BitVec.add_zero _).symm

/-- The stack argument, as a cut's load of it. -/
theorem ArmPre.arg_load (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : Std1 c = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) :
    (Sym.load 6 0 8).eval (c.envAt k g st.data) = BitVec.ofNat 64 ps.length := by
  have hC := hW.ctx hS
  have b6 : (c.envAt k g st.data).base 6 = off (rspOf m0) 8 := Env.base_eq (n := 8) (region1_eq hA hc (by decide))
  refine ProverX64V3Clmul.Trace.eval_load ?_
  rw [b6, BitVec.add_zero]
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [show (c.envAt k g st.data).mem0 = st.data.dmem from rfl,
      mine_kept hC hA (std1_dirty hc) (hW.arg_mine hS hu)]
    exact hW.cnt.1 u hu
  · rw [← hW.cnt.2]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    rw [show (c.envAt k g st.data).mem0 = st.data.dmem from rfl,
      mine_kept hC hA (std1_dirty hc) (hW.arg_mine hS (List.mem_range.mp hu))]

sym_walk wPsh := run code jtQ cutsQ psh.i psh.S

/-- **The part of a run**, and the next run or the end. -/
theorem psh_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) psh (AtPsh rt σ0 m0 N deep n ps cap i parts r) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ parts g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dn
        (AtDn rt σ0 m0 N deep n ps cap parts) g st' (rtRel σ0.own)) ∨
      ∃ parts g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) hd (AtHd rt σ0 m0 N deep n ps cap (i + r) parts) g st'
        (rtRel σ0.own)) st := by
  have hC := hW.ctx hS
  have hc : Std1 psh = true := by decide +kernel
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  obtain ⟨hR, hG, hrun, hroom, h33⟩ := hA.p
  have hle := hrun.le
  have hfew := hR.few
  have l6 : (Sym.load 6 0 8).eval (psh.envAt k g st.data) = BitVec.ofNat 64 ps.length := hW.arg_load hS hc hA
  have e44 : (Sym.var 44).eval (psh.envAt k g st.data) = BitVec.ofNat 64 (ps.length - (i + r)) := hG.g44
  have e49 : (Sym.bin .add .W64 (.var 49) (.lit 1)).eval (psh.envAt k g st.data) = BitVec.ofNat 64 (parts.length + 1) :=
    add_ev (env := psh.envAt k g st.data) (a := .var 49) (b := .lit 1) (n := 1) hR.g49 rfl
  have hv : ∀ u < 6, (([.var 47, .var 52, .var 46, .var 50,
      .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 28) (.lit 8)), .var 50] : List Sym).getD u (.lit 0)).eval
      (psh.envAt k g st.data) =
      (partW (g 40) (reg m0 .r9) (g 24) n (i, r)).getD u 0 := fun u hu => by
    match u, hu with
    | 0, _ => exact hG.g47
    | 1, _ => exact hG.g52
    | 2, _ => exact hG.g46
    | 3, _ => exact hG.g50
    | 4, _ => exact addr8 (env := psh.envAt k g st.data) (a := .var 24) (b := .var 28) (x := g 24) rfl hG.g28
    | 5, _ => exact hG.g50
  have hruns := RunsTo.snoc hR.runs hrun
  have hlen : (parts ++ [(i, r)]).length = parts.length + 1 := by simp
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wPsh ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have h0 : g 44 = 0 := (zero_test (.var 44) hc1.1).mp rfl
    have h0 := congrArg BitVec.toNat (hG.g44.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at h0
    have hend : i + r = ps.length := by omega
    have hok : edgeOk2 [(49, .bin .add .W64 (.var 49) (.lit 1)), (54, .un .trunc .W32 (.bin .merge .W8
        (.bin .shl .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 4))
        (.ite (.cmp .eq .W64 (.var 42) (.lit 0)) (.lit 1) (.lit 0)))), (55, .load 6 0 8)] psh dn 7 wPsh.S0
        [(0, 0, 608), (7, 0, 48)] = true := by decide +kernel
    have h1 := push_leaf hW hS hc rfl hA hR.arm hR.at_ hroom h33 hm (edgeOk2_within hok)
      (by decide +kernel) (by decide +kernel) hv
    rw [hend] at hruns
    refine .done _ (.inl ⟨_, _, to_edge hA hc hm (B := dn) hpc hok (by decide +kernel) (by decide +kernel)
      rfl rfl (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
      ⟨⟨h1.1.ghosts fun j hj => ghostsKept_gOf (by decide +kernel) hj, hR.tot, hruns, h1.2, by omega, hR.cap0, hR.g42,
        by rw [hlen]; exact e49⟩, l6, ?_⟩⟩)
    have h42 : (SBool.cmp .eq .W64 (.var 42) (.lit 0)).eval (psh.envAt k g st.data) = false := by
      have := hR.cap0
      rw [eq_ev (env := psh.envAt k g st.data) (a := .var 42) (b := .lit 0) (n := 0) hR.g42 rfl (by omega) (by decide),
        decide_eq_false_iff_not]
      omega
    show low .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 _ ((Sym.ite (.cmp .eq .W64 (.var 42) (.lit 0)) (.lit 1)
      (.lit 0)).eval (psh.envAt k g st.data)))) = 0
    rw [show (Sym.ite (.cmp .eq .W64 (.var 42) (.lit 0)) (.lit 1) (.lit 0)).eval (psh.envAt k g st.data) = 0 by
      show (if (SBool.cmp .eq .W64 (.var 42) (.lit 0)).eval (psh.envAt k g st.data) then _ else _) = _
      rw [h42]; rfl]
    exact flag_zero _
  · have h0 : ps.length - (i + r) ≠ 0 := fun h => by
      have := (zero_test (.var 44) hc1.1).mpr (hG.g44.trans (by rw [h]; rfl))
      cases this
    have hok : edgeOk2 [(28, .var 51), (32, .bin .add .W64 (.var 46) (.bin .mul .W64 (.var 50) (.lit 8))),
        (46, .bin .add .W64 (.var 46) (.bin .mul .W64 (.var 50) (.lit 8))),
        (47, .bin .add .W64 (.var 47) (.bin .mul .W64 (.var 52) (.lit 8))), (49, .bin .add .W64 (.var 49) (.lit 1))]
        psh hd 7 wPsh.S1 [(0, 0, 608), (7, 0, 48)] = true := by decide +kernel
    have h1 := push_leaf hW hS hc rfl hA hR.arm hR.at_ hroom h33 hm (edgeOk2_within hok)
      (by decide +kernel) (by decide +kernel) hv
    have e46 : (Sym.bin .add .W64 (.var 46) (.bin .mul .W64 (.var 50) (.lit 8))).eval (psh.envAt k g st.data) =
        off (reg m0 .r9) (8 * (i + r)) := by
      rw [addr8 (env := psh.envAt k g st.data) (a := .var 46) (b := .var 50) (x := g 46) rfl hG.g50, hG.g46, off, off,
        addr_add, off, Nat.mul_add]
    have e47 : (Sym.bin .add .W64 (.var 47) (.bin .mul .W64 (.var 52) (.lit 8))).eval (psh.envAt k g st.data) =
        off (g 40) (8 * (n * (i + r))) := by
      rw [addr8 (env := psh.envAt k g st.data) (a := .var 47) (b := .var 52) (x := g 47) rfl hG.g52, hG.g47, off, off,
        addr_add, off, Nat.mul_add n, Nat.mul_add 8]
    exact .done _ (.inr ⟨_, _, to_read hC hW hS hA hc hm (B := hd) hpc hok (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl rfl rfl (i := i + r) (by omega) e46 e46
      ⟨⟨h1.1.ghosts fun j hj => ghostsKept_gOf (by decide +kernel) hj, hR.tot, hruns, h1.2, by omega, hR.cap0, hR.g42,
          by rw [hlen]; exact e49⟩,
        ⟨by omega, hG.g51, hG.g44, e46, e47, hG.g48⟩, e46⟩⟩)

end

end

end ProverAsm.Commit.X64.Rows
