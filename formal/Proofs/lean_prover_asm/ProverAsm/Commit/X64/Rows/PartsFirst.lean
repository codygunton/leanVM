module

public import ProverAsm.Commit.X64.Rows.PartsFacts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.PartsCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword kept before its deep layers: the output's block, and the first part

`qd_step` allocates the output, `f1_run` finds the end of the first run, `f2_step` allocates the parts' block, and
`fs_step` writes the first part. A null block ends at a stop entry. `push_leaf` is what a leaf that writes one part
gives.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- The output's block. -/
abbrev outB (n cnt : Nat) (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 40, 8 * (n * cnt))

/-- The parts' block. -/
abbrev partB (cap : Nat) (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 41, 48 * cap)

section
variable [Host]

/-- With the output's block. -/
structure AtOut (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  arm : Arm rt σ0 m0 N deep n ps [outB n ps.length g] g d
  tot : g 38 = BitVec.ofNat 64 (n * ps.length)

/-- In the loop that finds the end of the first run, at position `i`. -/
structure AtF1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop extends AtOut rt σ0 m0 N deep n ps g d where
  pos : 0 < i
  lt : i < ps.length
  same : ∀ j < i, keyAt ps (N - deep) (0 + j) = keyAt ps (N - deep) 0
  g28 : g 28 = BitVec.ofNat 64 i
  g43 : g 43 = BitVec.ofNat 64 (ps.getD (i - 1) 0)
  g32 : g 32 = off (reg m0 .r9) (8 * i)

/-- At the end of the first run, of `r` positions. -/
structure AtF2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (r : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop extends AtOut rt σ0 m0 N deep n ps g d where
  run : MaxRun ps (N - deep) 0 r
  g28 : g 28 = BitVec.ofNat 64 r

/-- The numbers of the first run. -/
structure Num1 (N deep n : Nat) (ps : List Nat) (r : Nat) (g : Nat → BitVec 64) : Prop where
  tot : g 38 = BitVec.ofNat 64 (n * ps.length)
  run : MaxRun ps (N - deep) 0 r
  g28 : g 28 = BitVec.ofNat 64 r
  g44 : g 44 = BitVec.ofNat 64 (ps.length - r)
  g45 : g 45 = BitVec.ofNat 64 (n * r)

/-- After the `malloc` of the parts. -/
def AtPv (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (r : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Num1 N deep n ps r g ∧ (g 41 = 0 → Host.refuses) ∧
    (g 41 ≠ 0 → Arm rt σ0 m0 N deep n ps [partB 4 g, outB n ps.length g] g d)

/-- **In the loop over the runs**: `i` positions are in `parts`, whose block has room for `cap`. -/
structure Runs (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap i : Nat)
    (parts : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  arm : Arm rt σ0 m0 N deep n ps [partB cap g, outB n ps.length g] g d
  tot : g 38 = BitVec.ofNat 64 (n * ps.length)
  runs : RunsTo ps (N - deep) i parts
  at_ : PartsAt d.dmem (g 41) (g 40) (reg m0 .r9) (g 24) n parts
  len : parts.length ≤ cap
  cap0 : 0 < cap
  g42 : g 42 = BitVec.ofNat 64 cap
  g49 : g 49 = BitVec.ofNat 64 parts.length

/-- The registers of the loop over the runs, at position `i`. -/
structure RunG (n : Nat) (ps : List Nat) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) : Prop where
  lt : i < ps.length
  g28 : g 28 = BitVec.ofNat 64 i
  g44 : g 44 = BitVec.ofNat 64 (ps.length - i)
  g46 : g 46 = off (reg m0 .r9) (8 * i)
  g47 : g 47 = off (g 40) (8 * (n * i))
  g48 : g 48 = BitVec.ofNat 64 (n * ps.length - n * i)

/-- At the head of the loop. -/
def AtHd (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap i : Nat)
    (parts : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Runs rt σ0 m0 N deep n ps cap i parts g d ∧ RunG n ps m0 i g ∧ g 32 = off (reg m0 .r9) (8 * i)

/-- **All the parts are made.** -/
def AtDn (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (cap : Nat)
    (parts : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Runs rt σ0 m0 N deep n ps cap ps.length parts g d ∧ g 55 = BitVec.ofNat 64 ps.length ∧ low .W8 (g 54) = 0

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-! ## The calls that end at `handle_error` -/

sym_walk wEr0 := run code jtQ [] erD.i erD.S
sym_walk wEr1 := run code jtQ [] (er 1358 1362).i (er 1358 1362).S

theorem er0_stop (hp : Placed code k) (href : Host.refuses)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) erD (fun g _ => g 58 = 8#64) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) AllocAbort st := by
  refine At2.walk hp hA (cuts := []) (jt := jtQ) wEr0 ⟨rfl, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (.of_raw hpc.1 (by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 58) rfl]
    show g 58 ≠ 0
    rw [hA.p]
    decide) href), trivial⟩

theorem er1_stop (hp : Placed code k) (href : Host.refuses)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (er 1358 1362) P g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) AllocAbort st := by
  refine At2.walk hp hA (cuts := []) (jt := jtQ) wEr1 ⟨rfl, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ (.of_raw hpc.1 (by
    rw [show reg st1.data .rdi = 8#64 from hm.regs .rdi (.lit 8) rfl]
    decide) href), trivial⟩

/-! ## The output -/

/-- The numbers of the arm fit. -/
theorem ArmPre.nums (hW : ArmPre rt S σ0 N n ps xs w m0) : 0 < n ∧ 0 < ps.length ∧ ps.length < 2 ^ 60 ∧ n < 2 ^ 60 ∧
    8 * (n * ps.length) < 2 ^ 63 ∧ 0 < n * ps.length := by
  have hn0 := hW.n0
  have hp0 := hW.ps0
  have hsz := hW.size
  have h1 : 1 * ps.length ≤ n * ps.length := Nat.mul_le_mul_right _ hn0
  have h2 : n * 1 ≤ n * ps.length := Nat.mul_le_mul_left _ hp0
  exact ⟨hn0, hp0, by omega, by omega, hsz, Nat.mul_pos hn0 hp0⟩

theorem Arm.g21 {bs : List (BitVec 64 × Nat)} {d : MachineData} (h : Arm rt σ0 m0 N deep n ps bs g d) :
    g 21 = BitVec.ofNat 64 ps.length := h.fix (21, BitVec.ofNat 64 ps.length) (by simp [fixB])

theorem Arm.g22 {bs : List (BitVec 64 × Nat)} {d : MachineData} (h : Arm rt σ0 m0 N deep n ps bs g d) :
    g 22 = BitVec.ofNat 64 n := h.fix (22, BitVec.ofNat 64 n) (by simp [fixB])

theorem Arm.g26 {bs : List (BitVec 64 × Nat)} {d : MachineData} (h : Arm rt σ0 m0 N deep n ps bs g d) :
    g 26 = BitVec.ofNat 64 (N - deep) := h.fix (26, BitVec.ofNat 64 (N - deep)) (by simp [fixB])

theorem Arm.g23 {bs : List (BitVec 64 × Nat)} {d : MachineData} (h : Arm rt σ0 m0 N deep n ps bs g d) :
    g 23 = BitVec.ofNat 64 (N - deep) := h.fix (23, BitVec.ofNat 64 (N - deep)) (by simp [fixB])

/-- **`Arm` with a block more**, at ghosts that agree on those it speaks of. -/
theorem Arm.more {bs bs' : List (BitVec 64 × Nat)} {d d' : MachineData} (h : Arm rt σ0 m0 N deep n ps bs g d)
    (hdf : d'.df = false) (hs : SameBlks (bs ++ [(g 24, 8 * ps.length)]) d.dmem d'.dmem)
    (hb : Blks rt σ0 m0 (bs' ++ [(g 24, 8 * ps.length)]) d') {g' : Nat → BitVec 64}
    (hg : ∀ j ∈ [21, 22, 23, 24, 25, 26, 36, 37], g' j = g j) : Arm rt σ0 m0 N deep n ps bs' g' d' := by
  have e : ∀ {j}, j ∈ [21, 22, 23, 24, 25, 26, 36, 37] → g' j = g j := fun hj => hg _ hj
  refine ⟨hdf, fixB_of h.fix (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide))
    (e (by decide)) (e (by decide)), ?_, ?_⟩
  · rw [e (by decide)]; exact hb
  · rw [e (by decide)]; exact h.low.same hs

/-- `Arm` at other ghosts. -/
theorem Arm.ghosts {bs : List (BitVec 64 × Nat)} {d : MachineData} (h : Arm rt σ0 m0 N deep n ps bs g d)
    {g' : Nat → BitVec 64} (hg : ∀ j ∈ [21, 22, 23, 24, 25, 26, 36, 37], g' j = g j) :
    Arm rt σ0 m0 N deep n ps bs g' d :=
  h.more h.df (fun _ _ _ _ => rfl) h.blks hg

sym_walk wQd := run code jtQ cutsQ qd.i qd.S

/-- **The output's `malloc`.** -/
theorem qd_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (h : Filled1 k rt S σ0 m0 N deep n ps st) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) om
      (fun g d => g 38 = BitVec.ofNat 64 (n * ps.length) ∧ (g 40 = 0 → Host.refuses) ∧ (g 40 ≠ 0 → AtOut rt σ0 m0 N deep n ps g d)) g st'
      (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  obtain ⟨g, hA0⟩ := h
  have hA := to_edge hA0 (by decide +kernel) hA0.m (B := qd) hA0.pc (σs := []) (lim := []) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (al := []) rfl (fun q hq => by cases hq)
    (fresh2_none (by decide)) (P' := Arm rt σ0 m0 N deep n ps []) hA0.p.arm
  have hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) qd (Arm rt σ0 m0 N deep n ps []) g st (rtRel σ0.own) := hA
  have hc : Std1 qd = true := by decide +kernel
  have hstd := hW.std7' hS hc hA
  have h21 := hA.p.g21
  have h22 := hA.p.g22
  have htot : (Sym.bin .mul .W64 (.var 22) (.var 21)).eval (qd.envAt k g st.data) = BitVec.ofNat 64 (n * ps.length) :=
    mul_ev (env := qd.envAt k g st.data) (a := .var 22) (b := .var 21) h22 h21
  have hsize : (Sym.bin .mul .W64 (.bin .mul .W64 (.var 22) (.var 21)) (.lit 8)).eval (qd.envAt k g st.data) =
      BitVec.ofNat 64 (n * ps.length * 8) := mul_ev htot rfl
  have hx : (BitVec.ofNat 64 (n * ps.length * 8)).toNat = 8 * (n * ps.length) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wQd ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨_, hc2, _⟩ => ?_, trivial⟩
  · have h0 := (zero_test _ hc1.1).mp rfl
    rw [hsize] at h0
    have := congrArg BitVec.toNat h0
    rw [hx, show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have hdi : (reg st1.data .rdi).toNat = 8 * (n * ps.length) := by
      rw [show reg st1.data .rdi = _ from
        hm.regs .rdi (.bin .mul .W64 (.bin .mul .W64 (.var 22) (.var 21)) (.lit 8)) rfl, hsize, hx]
    refine Eventually.mono (malloc_held hC hW.al hSr hmal hA hc hstd (no_reg (by decide)) hA.p.df hA.p.blks hm hpc (B := om)
      rfl rfl hdi (by omega) (σs := [(38, .bin .mul .W64 (.var 22) (.var 21))]) (j := 40) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (by decide +kernel) fun d2 g' hg' hdf hs hcase => ?_) fun _ h => .inr h
    subst hg'
    refine ⟨htot, fun h0 => ProverAsm.Runtime.cause_of_null hcase h0, fun h0 => ⟨hA.p.more hdf hs (bs' := [outB n ps.length _]) ?_ (fun j hj => ?_), htot⟩⟩
    · exact (hcase.resolve_left fun h => h0 h.1).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · -- the size fits
    exact (size_fits' htot hsz hc2.1).elim

sym_walk wOm := run code jtQ cutsQ om.i om.S

/-- **After it**: a null block ends at `handle_error`. -/
theorem om_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) om
      (fun g d => g 38 = BitVec.ofNat 64 (n * ps.length) ∧ (g 40 = 0 → Host.refuses) ∧ (g 40 ≠ 0 → AtOut rt σ0 m0 N deep n ps g d)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) ou
      (fun g d => AtOut rt σ0 m0 N deep n ps g d ∧ g 32 = off (reg m0 .r9) (8 * 0)) g st' (rtRel σ0.own)) st := by
  have hC := hW.ctx hS
  have hc : Std1 om = true := by decide +kernel
  have hstd := hW.std7' hS hc hA
  obtain ⟨-, hR, hP⟩ := hA.p
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wOm ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc0, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · exact Eventually.mono (er0_stop hp (hR ((zero_test (.var 40) hc0.1).mp rfl)) (to_edge hA hc hm (B := erD) hpc (σs := [(58, .lit 8)]) (lim := [(0, 0, 608)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (al := []) rfl
      (fun q hq => by cases hq) (fresh2_none (by decide)) (P' := fun g _ => g 58 = 8#64) rfl)) fun _ h => .inl h
  · have h0 : g 40 ≠ 0 := fun h => by
      have := (zero_test (.var 40) hc1.1).mpr h
      cases this
    have hP := hP h0
    have h32 : g 9 = off (reg m0 .r9) (8 * 0) := (hA.fixed.regs .r9).trans (BitVec.add_zero _).symm
    have hok : edgeOk2 [(32, .var 9)] om ou 7 wOm.S1 [(0, 0, 608)] = true := by decide +kernel
    have harm := hP.arm.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
      (g' := gOf [(32, .var 9)] (om.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
    obtain ⟨hnw, hres, hmine⟩ := hW.pos_mine hS hW.ps0 h32
    refine .done _ (.inr ⟨_, to_edge hA hc hm (B := ou) hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
      (by decide +kernel) (al := [(.var 9, 7, 0)]) rfl (fun q hq => ?_)
      (fresh_read hC (gr := 32) (by decide) (by decide +kernel) rfl rfl rfl
        ((fix7 hA hc).kept fun j hj => ghostsKept_gOf (by decide +kernel) hj) hnw hmine hres
        fun j hj => mine_leaf hC hA (std1_dirty hc) hm (edgeOk2_within hok) (by decide +kernel) (hmine j hj))
      ⟨⟨harm.1, hP.tot⟩, h32⟩⟩)
    obtain rfl := List.mem_singleton.mp hq
    exact (BitVec.add_zero _).symm

/-! ## The first run -/

/-- The next position to read, as an eighth region. -/
theorem to_read (hC : Ctx 608 S [] σ0 m0) (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {B : Cut2}
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs c B 7 Sy lim = true) (ht : LimB c lim = true) (hl : LimOk c lim = true) (hB : Std1 B = true)
    (hd : B.dirty = [(0, 0, 608)]) (hbd : B.bounds = []) (hgk : GhostsKept σs [] keep7 = true)
    (hrs : B.rs = rs1 ++ [(32, 8)]) (hro : B.ro = [2, 3, 4, 5, 6, 7]) (hbn : B.born = []) {e : Sym}
    (hal : B.aliases = [(.ptr 0 616, 6, 0), (e, 7, 0)]) {i : Nat} (hi : i < ps.length)
    (h32 : gOf σs (c.envAt k g st.data) 32 = off (reg m0 .r9) (8 * i))
    (he : e.eval (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data) = off (reg m0 .r9) (8 * i))
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (c.envAt k g st.data)) st1.data) :
    At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) B P' (gOf σs (c.envAt k g st.data)) st1 (rtRel σ0.own) := by
  obtain ⟨hnw, hres, hmine⟩ := hW.pos_mine hS hi h32
  refine to_edge hA hc hm hpc hok ht hB hd hbd hgk (al := [(e, 7, 0)]) hal (fun q hq => ?_)
    (fresh_read hC (gr := 32) (by decide) hB hrs hro hbn
      ((fix7 hA hc).kept fun j hj => ghostsKept_gOf hgk hj) hnw hmine hres
      fun j hj => mine_leaf hC hA (std1_dirty hc) hm (edgeOk2_within hok) hl (hmine j hj)) hP
  obtain rfl := List.mem_singleton.mp hq
  have b7 : (B.envAt k (gOf σs (c.envAt k g st.data)) st1.data).base 7 = gOf σs (c.envAt k g st.data) 32 :=
    Env.base_eq (n := 8) (by show (B.regions _)[7]? = _; rw [Cut.regions_get, hrs]; rfl)
  show e.eval _ = _ + BitVec.ofInt 64 0
  rw [he, b7, h32]
  exact (BitVec.add_zero _).symm

omit [Host] in
/-- An address at 8 times a count. -/
theorem addr8 [Host] {env : Env} {a b : Sym} {x : BitVec 64} {i : Nat} (ha : a.eval env = x)
    (hb : b.eval env = BitVec.ofNat 64 i) :
    (Sym.bin .add .W64 a (.bin .mul .W64 b (.lit 8))).eval env = off x (8 * i) := by
  show BinOp.apply .add .W64 (a.eval env) ((Sym.bin .mul .W64 b (.lit 8)).eval env) = _
  rw [ha, mul_ev (n := 8) hb rfl, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]

sym_walk wOu := run code jtQ cutsQ ou.i ou.S

/-- **To the first run**: one position alone, or the loop. -/
theorem ou_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) ou
      (fun g d => AtOut rt σ0 m0 N deep n ps g d ∧ g 32 = off (reg m0 .r9) (8 * 0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) f1
        (AtF1 rt σ0 m0 N deep n ps 1) g st' (rtRel σ0.own)) ∨
      ∃ r g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) f2 (AtF2 rt σ0 m0 N deep n ps r) g st' (rtRel σ0.own))
      st := by
  have hC := hW.ctx hS
  have hc : Std1 ou = true := by decide +kernel
  obtain ⟨hP, h32⟩ := hA.p
  have hstd := hW.pos_std hS hc hA rfl hW.ps0 h32
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  have h21 := hP.arm.g21
  have e21 : (Sym.var 21).eval (ou.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
  have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  have hld := hW.pos_load hS hc hA rfl hW.ps0 h32
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wOu ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have h0 : g 21 = 0 := (zero_test (.var 21) hc1.1).mp rfl
    have := congrArg BitVec.toNat (h21.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · have hne : (!(SBool.cmp .eq .W64 (.var 21) (.lit 1)).eval (ou.envAt k g st.data)) = true := hc1.1
    rw [eq_ev (n := 1) e21 rfl (by omega) (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at hne
    have hok : edgeOk2 [(28, .lit 1), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.lit 1) (.lit 8))),
        (43, .load 7 0 8)] ou f1 7 wOu.S1 [(0, 0, 608)] = true := by decide +kernel
    have harm := hP.arm.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
      (g' := gOf [(28, .lit 1), (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.lit 1) (.lit 8))),
        (43, .load 7 0 8)] (ou.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
    have e32 := addr8 (env := ou.envAt k g st.data) (a := .var 9) (b := .lit 1) (i := 1) h9 rfl
    exact .done _ (.inl ⟨_, to_read hC hW hS hA hc hm (B := f1) hpc hok (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl rfl rfl (i := 1) (by omega) e32
      (addr8 (a := .var 9) (b := .var 28) h9 rfl)
      ⟨⟨harm.1, hP.tot⟩, by decide, by omega, fun j hj => by rw [show j = 0 by omega], rfl, hld, e32⟩⟩)
  · have heq : (!(SBool.cmp .eq .W64 (.var 21) (.lit 1)).eval (ou.envAt k g st.data)) = false := hc1.1
    rw [eq_ev (n := 1) e21 rfl (by omega) (by decide), Bool.not_eq_false', decide_eq_true_eq] at heq
    have hok : edgeOk2 [(28, .var 21)] ou f2 7 wOu.S2 [(0, 0, 608)] = true := by decide +kernel
    have harm := hP.arm.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
      (g' := gOf [(28, .var 21)] (ou.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
    exact .done _ (.inr ⟨ps.length, _, to_edge hA hc hm (B := f2) hpc hok (by decide +kernel) (by decide +kernel)
      rfl rfl (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
      ⟨⟨harm.1, hP.tot⟩, ⟨by omega, by omega, fun j hj => by rw [show j = 0 by omega], fun h => by omega⟩, h21⟩⟩)

sym_walk wF1 := run code jtQ cutsQ f1.i f1.S

/-- After the parts' `malloc`, at one of its two returns. -/
def Pv' (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (st : MachineState) : Prop :=
  ∃ i r g, (i = 1226 ∨ i = 1356) ∧ At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (pv i)
    (AtPv rt σ0 m0 N deep n ps r) g st (rtRel σ0.own)

/-- At the end of the first run. -/
def F2' (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat)
    (st : MachineState) : Prop :=
  ∃ r g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) f2 (AtF2 rt σ0 m0 N deep n ps r) g st (rtRel σ0.own)

/-- The sub-block of a position, as the code finds it. -/
theorem key_ev (hW : ArmPre rt S σ0 N n ps xs w m0) {env : Env} {a b : Sym} {ls j : Nat} (hls : ls < 64)
    (ha : a.eval env = BitVec.ofNat 64 (ps.getD j 0)) (hb : b.eval env = BitVec.ofNat 64 ls) :
    (Sym.bin .shr .W64 a b).eval env = BitVec.ofNat 64 (keyAt ps ls j) ∧ keyAt ps ls j < 2 ^ 64 := by
  have h := hW.lt64 j
  refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h⟩
  show BinOp.apply .shr .W64 (a.eval env) (b.eval env) = _
  rw [ha, hb]
  exact shr_ofNat hls h

/-- **The loop that finds the end of the first run.** If the run is all the positions, the parts' block comes next. -/
theorem f1_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (hls : N - deep < 64) : ∀ r i, i + r + 1 = ps.length → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) f1 (AtF1 rt σ0 m0 N deep n ps i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => F2' k rt S σ0 m0 N deep n ps st' ∨ Pv' k rt S σ0 m0 N deep n ps st') st
  | r, i, hr, g, st, hA => by
    have hS : 608 ≤ S := by omega
    have hC := hW.ctx hS
    have hc : Std1 f1 = true := by decide +kernel
    obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
    obtain ⟨⟨harm, h38⟩, hi0, hilt, hsame, h28, h43, h32⟩ := hA.p
    have hstd := hW.pos_std hS hc hA rfl hilt h32
    have h21 := harm.g21
    have e21 : (Sym.var 21).eval (f1.envAt k g st.data) = BitVec.ofNat 64 ps.length := h21
    have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
    have hld := hW.pos_load hS hc hA rfl hilt h32
    have k1 := key_ev hW (env := f1.envAt k g st.data) (a := .var 43) (b := .var 26) hls h43 harm.g26
    have k2 := key_ev hW (env := f1.envAt k g st.data) (b := .var 26) hls hld harm.g26
    have e28 : (Sym.bin .add .W64 (.var 28) (.lit 1)).eval (f1.envAt k g st.data) = BitVec.ofNat 64 (i + 1) :=
      add_ev (env := f1.envAt k g st.data) (a := .var 28) (b := .lit 1) (m := i) (n := 1) h28 rfl
    have hprev : keyAt ps (N - deep) (i - 1) = keyAt ps (N - deep) 0 := by
      have := hsame (i - 1) (by omega); rwa [Nat.zero_add] at this
    refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wF1 ⟨trivial, trivial, rfl, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
    · have hne : (!(SBool.cmp .eq .W64 (.bin .shr .W64 (.var 43) (.var 26))
          (.bin .shr .W64 (.load 7 0 8) (.var 26))).eval (f1.envAt k g st.data)) = true := hc1.1
      rw [eq_ev k1.1 k2.1 k1.2 k2.2, Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [] f1 f2 7 wF1.S0 [(0, 0, 608)] = true := by decide +kernel
      have h1 := harm.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
        (g' := gOf [] (f1.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
      exact .done _ (.inl ⟨i, _, to_edge hA hc hm (B := f2) hpc hok (by decide +kernel) (by decide +kernel) rfl rfl
        (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
        ⟨⟨h1.1, h38⟩, ⟨hi0, by omega, hsame, fun _ h => hne (by rw [Nat.zero_add] at h; rw [hprev, h])⟩, h28⟩⟩)
    · have heq : (!(SBool.cmp .eq .W64 (.bin .shr .W64 (.var 43) (.var 26))
          (.bin .shr .W64 (.load 7 0 8) (.var 26))).eval (f1.envAt k g st.data)) = false := hc1.2.1
      rw [eq_ev k1.1 k2.1 k1.2 k2.2, Bool.not_eq_false', decide_eq_true_eq] at heq
      have hne : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (f1.envAt k g st.data)) =
          true := hc1.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
      have hok : edgeOk2 [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (43, .load 7 0 8)] f1 f1 7 wF1.S1 [(0, 0, 608)] = true := by decide +kernel
      have h1 := harm.leaf hC hA hstd (no_reg (by decide)) hm (edgeOk2_within hok) (by decide +kernel)
        (g' := gOf [(28, .bin .add .W64 (.var 28) (.lit 1)),
          (32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.bin .add .W64 (.var 28) (.lit 1)) (.lit 8))),
          (43, .load 7 0 8)] (f1.envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
      have e32 := addr8 (env := f1.envAt k g st.data) (a := .var 9) h9 e28
      match r, hr with
      | 0, hr => omega
      | r + 1, hr =>
        exact f1_run hp hmal hSr hW hls r (i + 1) (by omega) _ _ (to_read hC hW hS hA hc hm (B := f1) hpc hok
          (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl rfl rfl
          (i := i + 1) (by omega) e32 (addr8 (a := .var 9) (b := .var 28) h9 e28)
          ⟨⟨h1.1, h38⟩, by omega, by omega, fun j hj => by
            rcases Nat.lt_or_ge j i with h | h
            · exact hsame j h
            · obtain rfl : j = i := by omega
              rw [Nat.zero_add, ← heq, hprev], e28, hld, e32⟩)
    · have heq : (!(SBool.cmp .eq .W64 (.bin .shr .W64 (.var 43) (.var 26))
          (.bin .shr .W64 (.load 7 0 8) (.var 26))).eval (f1.envAt k g st.data)) = false := hc1.2.1
      rw [eq_ev k1.1 k2.1 k1.2 k2.2, Bool.not_eq_false', decide_eq_true_eq] at heq
      have he : (!(SBool.cmp .eq .W64 (.var 21) (.bin .add .W64 (.var 28) (.lit 1))).eval (f1.envAt k g st.data)) =
          false := hc1.1
      rw [eq_ev e21 e28 (by omega) (by omega), Bool.not_eq_false', decide_eq_true_eq] at he
      have hdi : (reg st1.data .rdi).toNat = 192 := by
        rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 192) rfl]; rfl
      refine Eventually.mono (malloc_held hC hW.al hSr hmal hA hc hstd (no_reg (by decide)) harm.df harm.blks hm hpc
        (B := pv 1356) rfl rfl hdi (by decide) (σs := [(28, .var 21), (44, .lit 0), (45, .var 38)]) (j := 41)
        (lim := [(0, 0, 608)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) rfl rfl rfl (by decide +kernel) (P' := AtPv rt σ0 m0 N deep n ps ps.length)
        fun d2 g' hg' hdf hs hcase => ?_) fun _ ⟨g', h⟩ => .inr ⟨1356, ps.length, g', .inr rfl, h⟩
      subst hg'
      refine ⟨⟨h38, ⟨by omega, by omega, fun j hj => ?_, fun h => by omega⟩, h21, ?_, h38⟩, fun h0 => ProverAsm.Runtime.cause_of_null hcase h0, fun h0 =>
        harm.more hdf hs (hcase.resolve_left fun h => h0 h.1).2 fun j hj => ?_⟩
      · rcases Nat.lt_or_ge j i with h | h
        · exact hsame j h
        · obtain rfl : j = i := by omega
          rw [Nat.zero_add, ← heq, hprev]
      · rw [Nat.sub_self]; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

sym_walk wF2 := run code jtQ cutsQ f2.i f2.S

/-- **At the end of the first run**: the parts' `malloc`. -/
theorem f2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (h : F2' k rt S σ0 m0 N deep n ps st) :
    Eventually (step1 Host.exe) (Pv' k rt S σ0 m0 N deep n ps) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  obtain ⟨r, g, hA⟩ := h
  have hc : Std1 f2 = true := by decide +kernel
  have hstd := hW.std7' hS hc hA
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  obtain ⟨⟨harm, h38⟩, hrun, h28⟩ := hA.p
  have hle := hrun.le
  rw [Nat.zero_add] at hle
  have hmle : n * r ≤ n * ps.length := Nat.mul_le_mul_left _ hle
  have e21 : (Sym.var 21).eval (f2.envAt k g st.data) = BitVec.ofNat 64 ps.length := harm.g21
  have e28 : (Sym.var 28).eval (f2.envAt k g st.data) = BitVec.ofNat 64 r := h28
  have e38 : (Sym.var 38).eval (f2.envAt k g st.data) = BitVec.ofNat 64 (n * ps.length) := h38
  have e45 : (Sym.bin .mul .W64 (.var 22) (.var 28)).eval (f2.envAt k g st.data) = BitVec.ofNat 64 (n * r) :=
    mul_ev (env := f2.envAt k g st.data) (a := .var 22) (b := .var 28) harm.g22 h28
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wF2 ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h : (SBool.cmp .ult .W64 (.var 21) (.var 28)).eval (f2.envAt k g st.data) = true := hc1.1
    rw [ult_ev e21 e28 (by omega) (by omega), decide_eq_true_eq] at h
    omega
  · exact (not_above e45 e38 (by omega) (by omega) hmle hc1.1).elim
  · have hdi : (reg st1.data .rdi).toNat = 192 := by
        rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 192) rfl]; rfl
    refine Eventually.mono (malloc_held hC hW.al hSr hmal hA hc hstd (no_reg (by decide)) harm.df harm.blks hm hpc
      (B := pv 1226) rfl rfl hdi (by decide) (σs := [(44, .bin .sub .W64 (.var 21) (.var 28)),
        (45, .bin .mul .W64 (.var 22) (.var 28))]) (j := 41) (lim := [(0, 0, 608)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel)
      (P' := AtPv rt σ0 m0 N deep n ps r) fun d2 g' hg' hdf hs hcase => ?_) fun _ ⟨g', h⟩ => ⟨1226, r, g', .inl rfl, h⟩
    subst hg'
    refine ⟨⟨h38, hrun, h28, sub_ev e21 e28 hle, e45⟩, fun h0 => ProverAsm.Runtime.cause_of_null hcase h0, fun h0 =>
      harm.more hdf hs (hcase.resolve_left fun h => h0 h.1).2 fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The parts' block is there: before the first part. -/
def AtFs (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (ps : List Nat) (r : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Num1 N deep n ps r g ∧ Arm rt σ0 m0 N deep n ps [partB 4 g, outB n ps.length g] g d ∧ g 33 = g 41

/-- **The block of the parts**, as an eighth region. -/
theorem pv_edge (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0) {i : Nat} (hc : Std1 (pv i) = true) {r : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) (pv i) (AtPv rt σ0 m0 N deep n ps r) g st (rtRel σ0.own))
    {Sy : SState} {st1 : MachineState} (hm : Match ((pv i).envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Host.addrOf (k + fs.i)) (h0 : g 41 ≠ 0)
    (hok : edgeOk2 [(33, .var 41)] (pv i) fs 7 Sy [] = true) (hl : WriteOk 7 [1] (pv i) [] = true)
    (ht : LimB (pv i) [] = true) :
    ∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) fs (AtFs rt σ0 m0 N deep n ps r) g' st1 (rtRel σ0.own) := by
  have hC := hW.ctx hS
  have hstd := hW.std7' hS hc hA
  obtain ⟨hnum, -, harm⟩ := hA.p
  have harm := harm h0
  have h1 := harm.leaf hC hA hstd (no_reg (Nat.le_refl 7)) hm (edgeOk2_within hok) hl
    (g' := gOf [(33, .var 41)] ((pv i).envAt k g st.data)) (fun j hj => ghostsKept_gOf (by decide +kernel) hj)
  obtain ⟨σ, hrt, hlive, hnb⟩ := h1.1.blks
  have hb := (hnb (partB 4 g) (List.mem_cons_self)).2.2
  have hb48 := NewBlk.sub hb (o := 0) (n' := 48) (by show 0 + 48 ≤ 48 * 4; decide) (by decide)
  rw [show (partB 4 g).1 + BitVec.ofNat 64 0 = g 41 from BitVec.add_zero _] at hb48
  refine ⟨_, to_edge hA hc hm (B := fs) hpc hok ht (by decide +kernel) rfl rfl (by decide +kernel)
    (al := [(.var 41, 7, 0)]) rfl (fun q hq => ?_)
    (fresh_new hW hS (gr := 33) (z := 48) (by decide) (by decide +kernel) rfl rfl
      ((fix7 hA hc).kept fun j hj => ghostsKept_gOf (by decide +kernel) hj) hb48)
    ⟨⟨hnum.tot, hnum.run, hnum.g28, hnum.g44, hnum.g45⟩, h1.1, rfl⟩⟩
  obtain rfl := List.mem_singleton.mp hq
  exact (BitVec.add_zero _).symm

sym_walk wPv := run code jtQ cutsQ (pv 1226).i (pv 1226).S
sym_walk wPv' := run code jtQ cutsQ (pv 1356).i (pv 1356).S

/-- **After the parts' `malloc`**: a null block ends at `handle_error`. -/
theorem pv_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0)
    (h : Pv' k rt S σ0 m0 N deep n ps st) :
    Eventually (step1 Host.exe) (fun st' => AllocAbort st' ∨ ∃ r g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) fs
      (AtFs rt σ0 m0 N deep n ps r) g st' (rtRel σ0.own)) st := by
  obtain ⟨i, r, g, hi, hA⟩ := h
  obtain ⟨-, hR, -⟩ := hA.p
  rcases hi with rfl | rfl
  · refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wPv ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, hc0, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
    · exact Eventually.mono (er1_stop hp (hR ((zero_test (.var 41) hc0.1).mp rfl)) (to_edge hA (by decide +kernel) hm (B := er 1358 1362) hpc (σs := [])
        (lim := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (al := [])
        rfl
        (fun q hq => by cases hq) (fresh2_none (by decide)) (P' := fun _ _ => True) trivial)) fun _ h => .inl h
    · exact .done _ (.inr ⟨r, pv_edge hS hW (by decide +kernel) hA hm hpc (fun h => by
        have := (zero_test (.var 41) hc1.1).mpr h
        cases this) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩)
  · refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wPv' ⟨trivial, trivial, trivial⟩ ?_
    refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc0, hpc⟩ => ?_, trivial⟩
    · have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 41) (.var 41)) (.lit 0)).eval
          ((pv 1356).envAt k g st.data) = false := (Bool.not_eq_true' _).mp hc1.1
      exact .done _ (.inr ⟨r, pv_edge hS hW (by decide +kernel) hA hm hpc (fun h => by
        have := (zero_test (.var 41) hz).mpr h
        cases this) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩)
    · exact Eventually.mono (er1_stop hp (hR ((zero_test (.var 41) ((Bool.not_eq_false' _).mp hc0.1)).mp rfl)) (to_edge hA (by decide +kernel) hm (B := er 1358 1362) hpc (σs := [])
        (lim := []) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (al := [])
        rfl
        (fun q hq => by cases hq) (fresh2_none (by decide)) (P' := fun _ _ => True) trivial)) fun _ h => .inl h

/-! ## A part -/

/-- **A leaf that writes one part** in the parts' block: the array has it, and the blocks, the places and the parts
before it are the same. -/
theorem push_leaf (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : Std1 c = true)
    (hrs : c.rs = rs1 ++ [(33, 48)])
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {cap : Nat}
    (harm : Arm rt σ0 m0 N deep n ps [partB cap g, outB n ps.length g] g st.data) {parts : List (Nat × Nat)}
    (hat : PartsAt st.data.dmem (g 41) (g 40) (reg m0 .r9) (g 24) n parts) (hlt : parts.length < cap)
    (h33 : g 33 = off (g 41) (48 * parts.length)) {Sy : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : WriteOk 7 [1] c lim = true) {v : List Sym} {p : Nat × Nat}
    (hfw : ∀ u < 6, ∀ t < 8, findWrite 7 (8 * u + t) Sy.mem = some (v.getD u (.lit 0), t))
    (hv : ∀ u < 6, (v.getD u (.lit 0)).eval (c.envAt k g st.data) =
      (partW (g 40) (reg m0 .r9) (g 24) n p).getD u 0) :
    Arm rt σ0 m0 N deep n ps [partB cap g, outB n ps.length g] g st1.data ∧
      PartsAt st1.data.dmem (g 41) (g 40) (reg m0 .r9) (g 24) n (parts ++ [p]) := by
  have hC := hW.ctx hS
  have hstd := hW.std7' hS hc hA
  have hmem : partB cap g ∈ [partB cap g, outB n ps.length g] ++ [(g 24, 8 * ps.length)] := List.mem_cons_self
  have hap := harm.blks.apart
  rw [List.cons_append, List.pairwise_cons] at hap
  have hnew := fun {b} hb {j} hj => harm.blks.new (b := b) hb (j := j) hj
  obtain ⟨σ, hrt, hlive, hnb⟩ := harm.blks
  have hnT := (hnb _ hmem).2.2
  have hnw := hnT.2.1
  unfold NoWrap at hnw
  dsimp only at hnw
  have hblks := harm.blks.leaf hC hA hstd hm hw hl fun r hr b z hb => by
    obtain ⟨-, rfl, rfl⟩ := region8 hrs hr hb
    exact ⟨partB cap g, hmem, 48 * parts.length, h33, by dsimp only; omega⟩
  -- a byte of a block that changed is one of the part's
  have hchg : ∀ {b : BitVec 64 × Nat}, b ∈ [partB cap g, outB n ps.length g] ++ [(g 24, 8 * ps.length)] →
      ∀ {j : Nat}, j < b.2 → (∀ i < 48, b.1 + BitVec.ofNat 64 j ≠ g 41 + BitVec.ofNat 64 (48 * parts.length + i)) →
      st1.data.dmem.get? (b.1 + BitVec.ofNat 64 j) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 j) :=
    fun {b} hb {j} hj hne => hm.sameOutside_within hA.wf hw _ fun h => by
      obtain ⟨r, hr, b', z, hb', i, hi, he⟩ := lim_new hC hstd hl h (hnew hb hj)
      obtain ⟨-, rfl, rfl⟩ := region8 hrs hr hb'
      rw [h33, off, addr_add] at he
      exact hne i hi he
  refine ⟨⟨(df_leaf hm).trans harm.df, harm.fix, hblks, fun j hj => ?_⟩, hat.snoc (fun i hi => ?_) fun u hu => ?_⟩
  · refine UsizeAt.of_eq (harm.low j hj) fun u hu => ?_
    rw [off, addr_add]
    have hpl : (g 24, 8 * ps.length) ∈ [partB cap g, outB n ps.length g] ++ [(g 24, 8 * ps.length)] := by simp
    refine hchg hpl (by dsimp only; omega) fun i hi he => ?_
    have hA := hap.1 (g 24, 8 * ps.length) (by simp)
    have hn2 := (hnb _ hpl).2.2.2.1
    refine not_apart_of (p := g 41 + BitVec.ofNat 64 (48 * parts.length + i)) (inRange_add _ (n := 48 * cap) (by omega))
      ?_ hnT.2.1 hn2 hA
    rw [← he]
    exact inRange_add _ (n := 8 * ps.length) (by omega)
  · refine hchg hmem (j := i) (by dsimp only; omega) fun i' hi' he => ?_
    have := congrArg BitVec.toNat he
    dsimp only at this
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · have hr7 : (c.envAt k g st.data).regions[7]? = some (g 33, 48) := by
      show (c.regions g)[7]? = _
      rw [Cut.regions_get, hrs]; rfl
    have := usize_leaf (off := 8 * u) (v := v.getD u (.lit 0)) hm hr7 (by omega) (hfw u hu)
    rwa [hv u hu, h33] at this

sym_walk wFs := run code jtQ cutsQ fs.i fs.S

/-- **The first part.** -/
theorem fs_step (hp : Placed code k) (hS : 608 ≤ S) (hW : ArmPre rt S σ0 N n ps xs w m0) {r : Nat}
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) fs (AtFs rt σ0 m0 N deep n ps r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ parts g, At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dn
        (AtDn rt σ0 m0 N deep n ps 4 parts) g st' (rtRel σ0.own)) ∨
      ∃ i parts g, 0 < i ∧ At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) hd (AtHd rt σ0 m0 N deep n ps 4 i parts) g st'
        (rtRel σ0.own)) st := by
  have hC := hW.ctx hS
  have hc : Std1 fs = true := by decide +kernel
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  obtain ⟨⟨h38, hrun, h28, h44, h45⟩, harm, h33⟩ := hA.p
  have hr0 := hrun.pos
  have hle := hrun.le
  rw [Nat.zero_add] at hle
  have hmle : n * r ≤ n * ps.length := Nat.mul_le_mul_left _ hle
  have h9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  have e44 : (Sym.var 44).eval (fs.envAt k g st.data) = BitVec.ofNat 64 (ps.length - r) := h44
  have e46 := addr8 (env := fs.envAt k g st.data) (a := .var 9) (b := .var 28) h9 h28
  have e47 := addr8 (env := fs.envAt k g st.data) (a := .var 40) (b := .var 45) (x := g 40) rfl h45
  have h33' : g 33 = off (g 41) (48 * ([] : List (Nat × Nat)).length) := h33.trans (BitVec.add_zero _).symm
  have hv : ∀ u < 6, (([.var 40, .var 45, .var 9, .var 28, .var 24, .var 28] : List Sym).getD u (.lit 0)).eval
      (fs.envAt k g st.data) = (partW (g 40) (reg m0 .r9) (g 24) n (0, r)).getD u 0 := fun u hu => by
    match u, hu with
    | 0, _ => exact (BitVec.add_zero _).symm
    | 1, _ => exact h45
    | 2, _ => exact h9.trans (BitVec.add_zero _).symm
    | 3, _ => exact h28
    | 4, _ => exact (BitVec.add_zero _).symm
    | 5, _ => exact h28
  have hruns : RunsTo ps (N - deep) r [(0, r)] := by
    have := RunsTo.snoc (ps := ps) (ls := N - deep) .nil hrun
    rwa [Nat.zero_add] at this
  refine At2.walk hp hA (cuts := cutsQ) (jt := jtQ) wFs ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have h0 : g 44 = 0 := (zero_test (.var 44) hc1.1).mp rfl
    have h0 := congrArg BitVec.toNat (h44.symm.trans h0)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at h0
    obtain rfl : r = ps.length := by omega
    have hok : edgeOk2 [(42, .lit 4), (49, .lit 1), (54, .lit 0), (55, .var 21)] fs dn 7 wFs.S0
        [(0, 0, 608), (7, 0, 48)] = true := by decide +kernel
    have h1 := push_leaf hW hS hc rfl hA harm (.nil : PartsAt _ _ _ _ _ n []) (by decide) h33' hm (edgeOk2_within hok)
      (by decide +kernel) (by decide +kernel) hv
    exact .done _ (.inl ⟨[(0, ps.length)], _, to_edge hA hc hm (B := dn) hpc hok (by decide +kernel) (by decide +kernel)
      rfl rfl (by decide +kernel) (al := []) rfl (fun q hq => by cases hq) (fresh2_none (by decide))
      ⟨⟨h1.1.ghosts fun j hj => ghostsKept_gOf (by decide +kernel) hj, h38, hruns, h1.2, by simp, by decide, rfl, rfl⟩,
        harm.g21, rfl⟩⟩)
  · have h0 : ps.length - r ≠ 0 := fun h => by
      have := (zero_test (.var 44) hc1.1).mpr (h44.trans (by rw [h]; rfl))
      cases this
    have hok : edgeOk2 [(32, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 28) (.lit 8))), (42, .lit 4),
        (46, .bin .add .W64 (.var 9) (.bin .mul .W64 (.var 28) (.lit 8))),
        (47, .bin .add .W64 (.var 40) (.bin .mul .W64 (.var 45) (.lit 8))), (48, .bin .sub .W64 (.var 38) (.var 45)),
        (49, .lit 1)] fs hd 7 wFs.S1 [(0, 0, 608), (7, 0, 48)] = true := by decide +kernel
    have h1 := push_leaf hW hS hc rfl hA harm (.nil : PartsAt _ _ _ _ _ n []) (by decide) h33' hm (edgeOk2_within hok)
      (by decide +kernel) (by decide +kernel) hv
    exact .done _ (.inr ⟨r, [(0, r)], _, hr0, to_read hC hW hS hA hc hm (B := hd) hpc hok (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl rfl rfl (i := r) (by omega) e46 e46
      ⟨⟨h1.1.ghosts fun j hj => ghostsKept_gOf (by decide +kernel) hj, h38, hruns, h1.2, by simp, by decide, rfl, rfl⟩,
        ⟨by omega, h28, h44, e46, e47, sub_ev (env := fs.envAt k g st.data) (a := .var 38) (b := .var 45) h38 h45 hmle⟩,
        e46⟩⟩)

end

end

end ProverAsm.Commit.X64.Rows
