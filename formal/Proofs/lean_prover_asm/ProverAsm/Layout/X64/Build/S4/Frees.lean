module

public import ProverAsm.Layout.X64.Build.S4.Step
public import ProverAsm.Layout.X64.Build.Disp.Taken

/-!
# The tables' fills (S4) (x86-64): the frees before the loop

- `start_step`: the padding block's lanes freed, if any (2009 to `cF1`). `f1_step`: the `Blocks`' buffer freed, if any
(to `cF2`).
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The state of S4 at a cut, the runtime's state and the workers' lines not said. -/
def PS4 [Host] (cold : Option Nat) (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (t : Nat) (fr : List (BitVec 64 × Nat)) (X : (Nat → BitVec 64 × Nat) → BufAddrs → Bufs →
    RtState → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ wins bP l ba σ, SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d ∧ X l ba bP σ g d

/-- No more said. -/
abbrev noS : (Nat → BitVec 64 × Nat) → BufAddrs → Bufs → RtState → (Nat → BitVec 64) → MachineData → Prop :=
    fun _ _ _ _ _ _ ↦ True

/-- The padding block's lanes: none (the capacity's word `-1`), or a block of S4's own, its pointer in R13. -/
def PadV [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (l : Nat → BitVec 64 × Nat)
    (ba : BufAddrs) (bP : Bufs) (σ : RtState)
    (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  g 206 = BitVec.allOnes 64 ∨ OwnB σ0 T sc m0 [] l ba bP σ g (g 211, 8 * (g 206).toNat)

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The target of an edge or a call up to the loop, by its directive. -/
theorem tgtF_of {i : Nat} {tg : Tgt} (h : tgtF i = some tg) :
    i = 2022 ∧ tg = { e := { B := cF1, call := some "free" } } ∨ i = 2027 ∧
        tg = { e := { B := cF2, call := some "free" } } ∨
      i = 2060 ∧ tg = { e := { B := cH 0 } } := by
  unfold tgtF at h
  split at h
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  · exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  · cases h

/-- An edge between two cuts of S4, `SG` with it. -/
theorem edge_sg (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {n t : Nat}
    (hn : 216 ≤ n) {fr : List (BitVec 64 × Nat)} {wins : Array Win} {bP : Bufs} {l : Nat → BitVec 64 × Nat}
    {ba : BufAddrs} {σ : RtState}
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data) (hA : AtT cd m0 A P g st)
    (hrs : A.rs = rsE) {lf : Leaf} {tg : Tgt}
    (hna : tg.na = []) (hnb : tg.nb = []) (hr : tg.e.res = []) (hrM : tg.e.resM = []) {st1 : MachineState}
    (E : EdgeAt n A g st.data cd lf tg st1)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ g', (∀ j < n, g' j = g j) → g' = gOf (σB tg.e lf.S) (A.envAt cd g st.data) →
      SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g' st1.data →
      (∀ q, σ0.own q ∨ Unm m0 q → st1.data.dmem.get? q = st.data.dmem.get? q) → P' g' st1.data) :
    ∃ g', AtT cd m0 tg.e.B P' g' st1 := by
  have he : ∀ j < n, gOf (σB tg.e lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low E.old _ hj
  obtain ⟨h1, h2⟩ := H.walk h hS8 hA hrs E.hm E.writes (fun j hj ↦ he j (by omega))
  have hregs := E.regs
  rw [hr, hrM] at hregs
  exact ⟨_, hA.edge E.hm E.pc E.ok (fresh2_none hregs) (fun _ hq ↦ absurd (hna ▸ hq) List.not_mem_nil) (fun _ hq ↦
      absurd (hnb ▸ hq) List.not_mem_nil)
    fun _ _ _ ↦ hP _ he rfl h1 h2⟩

/-- **The padding block's lanes freed**, if any (2009 to 2022). -/
theorem start_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr)
    (hA : AtT cd m0 c2009 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 [] (PadV σ0 T sc m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', AtT cd m0 cF1 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 [] noS)
        g' s)
        st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨wins, bP, l, ba, σ, H, hpad⟩ := id hA.p
  refine walk_step hp hA tgtF_cut c2009_ok (fun _ hx ↦ absurd hx Bool.false_ne_true) (fun lf tg s ht E hk ↦ ?_) fun lf
      tg lb s ht C hk ↦ ?_
  · rcases tgtF_of ht with ⟨hi, rfl⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
    · exact .done _ (edge_sg h hS8 (Nat.le_refl _) H hA rfl rfl rfl rfl rfl E fun g' _ _ h1 _ ↦
        ⟨wins, bP, l, ba, σ, h1, trivial⟩)
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
  · rcases tgtF_of ht with ⟨hi, rfl⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
    · rw [hi, show c2009.i = 2009 from rfl] at hk
      simp only [clF, Bool.and_eq_true] at hk
      obtain ⟨⟨-, ha⟩, hc⟩ := hk
      obtain ⟨hrsp, hrdi⟩ := C.args ha
      obtain rfl := Option.some.inj C.lab
      -- the capacity is no `-1`: the code tested it
      have hown : OwnB σ0 T sc m0 [] l ba bP σ g (g 211, 8 * (g 206).toNat) := hpad.resolve_left fun hz ↦ by
        have h1 := mem_of_allOf C.hl.2.1 (List.contains_iff_mem.1 hc)
        have h2 : (!CmpOp.apply .ult .W64 (g 206 - 1#64) 18446744073709551614#64) = false := h1
        rw [hz] at h2
        exact absurd h2 (by decide)
      exact (H.free (B := cF1) h hSr hfree hA rfl rfl (.inl C.stop) C.ok hrsp C.regs (Nat.le_refl _) C.old C.hl hrdi
          hown.live hown.bytes
        (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ hb ↦ hb) hown.new hown.line hown.off).mono
          fun _ ⟨g', hA'⟩ ↦ ⟨g', hA'.imp (let ⟨σ2, h1, _⟩ := hA'.p; ⟨wins, bP, l, ba, σ2, h1, trivial⟩)⟩
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true

/-- The `Blocks`' capacity and buffer, as ghosts. -/
theorem blocks_ghost (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld) {k : Nat}
    {it : BitVec 64}
    {d : MachineData} (hB : PB k it m0 g d) :
    g 27 = BitVec.ofNat 64 a.blocksCap ∧ g 28 = a.blocksBuf := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  obtain ⟨⟨cap, c1, c2, -⟩, -⟩ := h.args.2.2.1.2.2.2 hL
  have hcap := h.args.2.2.2.1 hL
  constructor
  · rw [hσ 27 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 27 = .load 2 0 8 from rfl]
    have hw := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap
    rw [← BitVec.add_zero (proveBuildLoc.blocks m0)] at hw
    exact ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' hw
  · rw [hσ 28 (by omega) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 28 = .load 2 8 8 from rfl]
    exact (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt c2)).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

/-- **The `Blocks`' buffer freed**, if any (2022 to 2027). -/
theorem f1_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hL : a.LanesHeld)
    (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    (hA : AtT cd m0 cF1 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0 [] noS) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', AtT cd m0 cF2 (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 0
        (freed1 a)
        noS) g' s) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨wins, bP, l, ba, σ, H, -⟩ := id hA.p
  obtain ⟨h27, h28⟩ := blocks_ghost h hL H.base.base
  -- the capacity is a word
  have hcapN : a.blocksCap < 2 ^ 64 := by
    have hcap := h.args.2.2.2.1 hL
    have := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
    rw [← this]
    exact ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (Nat.le_refl 8)
  refine walk_step hp hA tgtF_cut cF1_ok (fun _ hx ↦ absurd hx Bool.false_ne_true) (fun lf tg s ht E hk ↦ ?_) fun lf tg
      lb s ht C hk ↦ ?_
  · rcases tgtF_of ht with ⟨hi, -⟩ | ⟨hi, rfl⟩ | ⟨hi, -⟩
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
    · rw [hi, show cF1.i = 2022 from rfl] at hk
      simp only [edF, Bool.and_eq_true] at hk
      have h0 : a.blocksCap = 0 := by
        have h1 := mem_of_allOf E.conds (List.contains_iff_mem.1 hk.2)
        have h2 : (CmpOp.apply .eq .W64 (g 27) 0#64) = true := h1
        rw [h27] at h2
        have h3 : BitVec.ofNat 64 a.blocksCap = 0#64 := by simpa [CmpOp.apply, low_W64] using h2
        have h4 := congrArg BitVec.toNat h3
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapN] at h4
      have hfr : freed1 a = [] := by simp [freed1, h0]
      rw [hfr]
      exact .done _ (edge_sg h hS8 (Nat.le_refl _) H hA rfl rfl rfl rfl rfl E fun g' _ _ h1 _ ↦
          ⟨wins, bP, l, ba, σ, h1, trivial⟩)
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
  · rcases tgtF_of ht with ⟨hi, -⟩ | ⟨hi, rfl⟩ | ⟨hi, -⟩
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true
    · rw [hi, show cF1.i = 2022 from rfl] at hk
      simp only [clF, Bool.and_eq_true] at hk
      obtain ⟨⟨-, ha⟩, hc⟩ := hk
      obtain ⟨hrsp, hrdi⟩ := C.args ha
      obtain rfl := Option.some.inj C.lab
      have h0 : a.blocksCap ≠ 0 := fun h0 ↦ by
        have h1 := mem_of_allOf C.hl.2.1 (List.contains_iff_mem.1 hc)
        have h2 : (CmpOp.apply .eq .W64 (g 27) 0#64) = false := h1
        rw [h27, h0] at h2
        exact absurd h2 (by decide)
      have hfr : freed1 a = [(a.blocksBuf, 200 * a.blocksCap)] := by simp [freed1, h0]
      have hyt : (a.blocksBuf, 200 * a.blocksCap) ∈ a.taken := by simp [BuildArgs.taken, h0]
      have hy0 := taken_live h hyt
      have hin : InRange a.blocksBuf (200 * a.blocksCap) a.blocksBuf :=
          by simp only [InRange, BitVec.sub_self, BitVec.toNat_zero]; omega
      have hfirm := taken_byte h hS8 ⟨_, hyt, hin⟩
      -- the buffer is no line: the lines are the runtime's bytes of the start
      have hline : ∀ i < T, (a.blocksBuf, 200 * a.blocksCap) ≠ lineBlock (l i) := fun i hi he ↦ by
        rcases H.past.lines i hi a.blocksBuf (he ▸ hin) with (h1 | h1 | ⟨j, hj, h1⟩) | ⟨b, hb, -⟩
        · exact hfirm.2.2.2.2 (.inl h1)
        · exact hfirm.2.2.2.2 (.inr h1)
        · refine live_not_both h.rtPre.2.2.1 hy0 ((lines0 h j hj).2.1 (line_pos h1)) (fun e ↦ taken_line h hyt hj e) hin
            h1
        · exact absurd hb List.not_mem_nil
      have hlive : (a.blocksBuf, 200 * a.blocksCap) ∈ σ.live := by
        rcases H.past.live_or hy0 with hx | hx | hx
        · obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
          exact absurd he.symm (taken_line h hyt (List.mem_range.1 hi))
        · exact absurd hx List.not_mem_nil
        · exact hx
      rw [hfr]
      exact (H.free (B := cF2) (y := (a.blocksBuf, 200 * a.blocksCap)) h hSr hfree hA rfl rfl (.inl C.stop) C.ok hrsp
          C.regs (Nat.le_refl _) C.old C.hl (hrdi.trans h28) hlive
        (fun q hq ↦ .inr ⟨_, List.mem_singleton_self _, hq⟩) (fun b hb ↦ List.mem_singleton.1 hb ▸ hyt) (fun _ hb ↦
            absurd hb List.not_mem_nil)
        (fun _ _ ↦ List.mem_singleton_self _) hline fun hx ↦ hfirm.2.2.2.2 (H.byte hx hin).2.1).mono
          fun _ ⟨g', hA'⟩ ↦ ⟨g', hA'.imp (let ⟨σ2, h1, _⟩ := hA'.p; ⟨wins, bP, l, ba, σ2, h1, trivial⟩)⟩
    · rw [hi] at hk; exact absurd (show false = true from hk) Bool.false_ne_true

end

end

#guard_axioms start_step
#guard_axioms f1_step

end ProverAsm.Layout.X64.Build.S4
