module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.StartK.PhaseB
public import ProverX64V3Clmul.Shim.StartK.KitB
public import ProverX64V3Clmul.Shim.StartK.Calls
public import ProverX64V3Clmul.Shim.StartK.Frames
public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.EntryCuts
import ProverAsm.Heavy

/-!
# `start`'s phase B: the names' walks and their proofs

The walks of phase B (`Shim/StartK/EntryCuts.lean`'s cuts `a39`, `fgR`, `x43`, `l44`, `u8R`) and
their steps:

- `stepB39`: no name, to `c56` (the bytes' count `0` with no name, its other side dead); else
  `finish_grow` (`FgSpec`) to `fgR`;
- `stepFgR`: the error to `retS` (`ALLOC_FAILED`), the block to `x43`;
- `stepX43`: the buffer's pointer, stored in two halves, a word, to `l44`;
- `stepL44`: name `j`'s byte count, within the bytes left (its other side dead), `from_utf8` to
  `u8R`;
- `stepU8R`: `from_utf8`'s `Ok` (its error dead), room for the name (`grow_one` dead), the `&str`
  stored, to `l44`, or past the last name, every byte used (its other side dead), to `c56`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wB39 := run code jt cutsB a39.i a39.S
sym_walk wFgR := run code jt cutsB fgR.i fgR.S
sym_walk wX43 := run code jt cutsB x43.i (x43.S.withKnownBytes 0 (slot 104) 8 (.var 31))
sym_walk wL44 := run code jt cutsB l44.i l44.S
sym_walk wU8R := run code jt cutsB u8R.i u8R.S
sym_walk wS48 := run code jt cutsB s48.i s48.S

/-- `finish_grow`'s result's words at `16(%rsp)`: the tag, the block. -/
def fgM : List (Nat × Nat × Nat) := [(0, 24, 125), (0, 32, 126)]

/-- The names' `Vec` with no name: capacity `0`, the dangling `8`, length `0`. -/
def σZ : List (Nat × Sym) := [(30, .lit 0), (31, .lit 8), (32, .lit 0)]

/-- The names' `Vec` made: no name stored, the buffer (ghost 126), its capacity the count. -/
def σX : List (Nat × Sym) :=
  [(120, .lit 0), (121, .lit 0), (122, .bin .shl .W64 (.var 108) (.lit 3)), (30, .var 108),
    (31, .var 126), (123, .var 106), (124, .var 107)]

section
variable [Host] {c : SC}

/-- The names' count's ghost. -/
theorem g108 {g : Nat → BitVec 64} (hg : GA c 8 8 g) :
    g 108 = BitVec.ofNat 64 c.A.names.length := hg.1 4 (by decide)

/-- The names' bytes' count's ghost. -/
theorem g106 {g : Nat → BitVec 64} (hg : GA c 8 8 g) : g 106 = BitVec.ofNat 64 c.tot :=
  hg.1 3 (by decide)

theorem names_nil_iff (h : SHyp c) {g : Nat → BitVec 64} (hg : GA c 8 8 g) :
    g 108 = 0#64 ↔ c.A.names = [] := by
  rw [g108 hg, ofNat_eq0_iff (show c.A.names.length < 2 ^ 64 from cnt_lt h (j := 4) (by decide)),
    List.length_eq_zero_iff]

theorem tot_nil {c : SC} (hn : c.A.names = []) : c.tot = 0 := by
  unfold SC.tot
  rw [hn]
  rfl

/-- `GA` at a leaf's ghosts, its substitution leaving ghosts `100` to `115` alone. -/
theorem ga_keep {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (henv : env.vars = g)
    (hσ : ∀ j, 100 ≤ j → j < 116 → σ.lookup j = none) (hg : GA c 8 8 g) : GA c 8 8 (gOf σ env) :=
  ⟨fun j hj ↦ by rw [gOfN (hσ _ (by omega) (by omega)), henv]; exact hg.1 j hj,
    fun j hj ↦ by rw [gOfN (hσ _ (by omega) (by omega)), henv]; exact hg.2 j hj⟩

/-! ## From `a39` -/

open ProverAsm.Runtime.X64.FinishGrow (FgPre nbOf old hdr) in
/-- **`a39`'s call of `finish_grow`** for the names' `16 n` bytes, `n` not zero: its return at
`fgR`, the tag and the block at `16(%rsp)`, the block `start`'s. -/
theorem b39_fg (h : SHyp c) (hfg : ProverAsm.Runtime.X64.FinishGrow.FgSpec ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym
      c.rt c.S 16)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c a39 (PA c 8 8) g s) {s1 : MachineState}
    (hm : Match (a39.envAt c.k g s.data) wB39.S0 s1.data)
    (hc : CondsOk (a39.envAt c.k g s.data) [((SBool.cmp .eq .W64 (.var 108) (.lit 0)).not, true)])
    (hpc : Stop.Ok (a39.envAt c.k g s.data) c.k s1
      (.call ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym 321)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c fgR (PFgR c) (gC [] [] fgM (a39.envAt c.k g s.data) s2.data) s2) s1 := by
  have hrs : a39.rs.take 6 = baseRs := rfl
  obtain ⟨hb, hg⟩ := hA.p
  have hw : writesWithin wB39.S0 dirty0 = true := by decide +kernel
  obtain ⟨hb1, hk1, -⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv, hth⟩, hin, hhole1, hag1⟩ := hb1
  have hrsp : rspOf s1.data = c.base := by
    have := leaf_ptr0 (A := a39) rfl hA.fixed hm (r := .rsp) (o := 0) (by decide +kernel)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 :=
    leaf_ptr0 rfl hA.fixed hm (r := .rdi) (o := 24) (by decide +kernel)
  have hrsi : reg s1.data .rsi = 0#64 := hm.regs .rsi (.lit 0) (by decide +kernel)
  have hrcx : reg s1.data .rcx = g 108 := hm.regs .rcx (.var 108) (by decide +kernel)
  have hr8 : reg s1.data .r8 = 8#64 := hm.regs .r8 (.lit 8) (by decide +kernel)
  have hr9 : reg s1.data .r9 = 16#64 := hm.regs .r9 (.lit 16) (by decide +kernel)
  have hlt := cnt_lt h (j := 4) (by decide)
  have hn0 : c.A.names.length ≠ 0 := fun h0 ↦ by
    have h108 : g 108 = 0#64 := by rw [g108 hg, h0]
    exact absurd ((cnd0n hc.1).mp h108) (by decide)
  have hold : old 16 s1.data = [] := by
    unfold old hdr ProverAsm.Statement.TranscriptTier.VecHdr.block
    simp [hrsi]
  have hnb : nbOf 16 s1.data = 16 * c.A.names.length := by
    unfold nbOf
    rw [hrcx, g108 hg, toNat_ofNat_lt (show c.A.names.length < 2 ^ 64 from hlt)]
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hb0 : (a39.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  obtain ⟨hmo, hnwo, hapo, hno, hgo⟩ :=
    objFrame h hn hk1 hrsp (o := 24) (n := 24) (by decide) (by decide) (by decide)
  have hpre : FgPre c.rt c.S 16 σ s1.data := by
    refine ⟨by call_rule hdf1, rtpre_of h hn hk1 hrsp, ?_, ?_, ?_, fun r hr ↦ ?_, ?_, ?_, ?_, ?_,
      fun r hr ↦ ?_, ?_⟩
    · rw [hr8]
      exact ⟨by decide, by decide⟩
    · rw [hr9]
      rfl
    · rw [hnb]
      omega
    · rw [hold] at hr
      cases hr
    · rw [hrdi]
      exact hmo
    · rw [hrdi]
      exact hnwo
    · rw [hrdi]
      exact hapo
    · rw [hrdi]
      exact hno
    · rw [hold] at hr
      cases hr
    · rw [hrdi]
      exact hgo
  refine call_step h hrs rfl hA (fun r b n h6 hr ↦ absurd (regions_lt hr) (by
      show ¬ r < 6
      omega)) hm hpc (todo := []) hn hth hk1 hrsp (hfg σ) hpre rfl
    (σs := []) (res := []) (resM := fgM) (lim := dirty0) (clim := [(0, 24, 48)]) (G := fun _ ↦ False)
    (fun _ h ↦ h.elim) (by decide +kernel) (by decide) rfl rfl (by decide +kernel)
    fun s2 hq ↦ ?_
  obtain ⟨hdf2, σ', hrp, hown', hres⟩ := hq
  have hhole2 : HoleKept s1.data s2.data := hres.elim (·.2.2.2) (·.2.2.2.2.2.2.2)
  rw [hr8] at hres
  rw [hold] at hrp hown' hres
  have hWF : ∀ a, InRange (reg s1.data .rdi) 24 a → InRange c.base (fsz + 8) a := fun a ha ↦
    inFrameOf h (o := 24) (n := 24) (by decide) (by decide) (by rw [← hrdi]; exact ha)
  have hnil : ∀ a, ¬ ProverAsm.Statement.TranscriptTier.InRegions [] a := fun a ⟨r, hr, _⟩ ↦ by
    cases hr
  have hrp := hrp.toPost hnil
  have hown : ∀ a, σ'.own a → σ.own a ∨ (s1.data.dmem.get? a).isNone := fun a ha ↦ by
    rcases hown' a ha with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact (hnil a h').elim
  refine ⟨σ', _, hrp, fun a ha ↦ ?_, hown, fun b hb ↦ (List.not_mem_nil hb).elim,
    fun hn2 _ _ _ ↦ ?_⟩
  · rcases ha with ha | ha
    · refine .inl ⟨(0, 24, 48), List.mem_singleton_self _, c.base, fsz + 8,
        base0 rfl hA.fixed s.data _, ?_⟩
      have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
        toNat_add_ofNat _ _ (by omega)
      rw [hrdi, inRange_iff (by omega), hx] at ha
      exact ⟨by simp only; omega, by simp only; omega⟩
    · exact (hnil a ha).elim
  have hW : ∀ a, (InRange (reg s1.data .rdi) 24 a ∨
      ProverAsm.Statement.TranscriptTier.InRegions [] a) → InFrame c a ∨ False := fun a ha ↦
    ha.elim (fun ha ↦ .inl (hWF a ha)) fun ha ↦ (hnil a ha).elim
  have hg' : GA c 8 8 (gC [] [] fgM (a39.envAt c.k g s.data) s2.data) := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
    · rw [gCsv rfl (by simp [fgM]; omega)]
      first | exact hg.1 j hj | exact hg.2 j hj
  have h125 : gC [] [] fgM (a39.envAt c.k g s.data) s2.data 125 =
      word s2.data.dmem (c.base + BitVec.ofNat 64 24) := by
    show word _ ((a39.envAt c.k g s.data).base 0 + _) = _
    rw [hb0]
  have h126 : gC [] [] fgM (a39.envAt c.k g s.data) s2.data 126 =
      word s2.data.dmem (c.base + BitVec.ofNat 64 24 + 8#64) := by
    show word _ ((a39.envAt c.k g s.data).base 0 + _) = _
    rw [hb0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  rcases hres with ⟨hw1, hl, hrf, -⟩ | ⟨hw0, hnb8, -, -, hhand, -, hl, -⟩
  · refine ⟨hn0, hg', [], base_call h hn ht hlv hth hin hk1 hrsp hrp hdf2 hW (fun _ h ↦ h.elim) hown
      (new := []) (.of_eq hl) List.nodup_nil (fun _ hb ↦ (List.not_mem_nil hb).elim)
      (hhole1.trans hhole2) hag1, .inl ⟨?_, rfl, (hrf (by
        have : c.A.names.length < 2 ^ 32 := (area_ok h (j := 4) (by decide)).1
        rw [hnb, show (8#64 : BitVec 64).toNat = 8 from rfl]; omega)).2⟩⟩
    rw [h125, ← hrdi]
    exact hw1
  · have hq : word s2.data.dmem (reg s1.data .rdi + 8#64) =
        gC [] [] fgM (a39.envAt c.k g s.data) s2.data 126 := by
      rw [h126, hrdi]
    rw [hq, hnb] at hl hhand
    refine ⟨hn0, hg', _, base_call h hn ht hlv hth hin hk1 hrsp hrp hdf2 hW (fun _ h ↦ h.elim) hown
      (new := [(_, 16 * c.A.names.length)]) (.of_eq hl) (List.nodup_singleton _) (fun b hb ↦ ?_)
      (hhole1.trans hhole2) hag1, .inr ⟨?_, by rw [← hnb]; exact hnb8, rfl⟩⟩
    · rw [List.mem_singleton] at hb
      subst hb
      refine ⟨by omega, fun i hi ↦ ?_⟩
      rcases (hhand.2.2 i hi).1 with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact (hnil _ h').elim
    · rw [h125, ← hrdi]
      exact hw0

/-- **`a39`'s walk**: no name, to `c56`; else `finish_grow`, to `fgR`. -/
theorem stepB39 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kC : ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s)
    (kF : ∀ g s, AtS c fgR (PFgR c) g s → Eventually (step1 Host.exe) Q s)
    (hfg : ProverAsm.Runtime.X64.FinishGrow.FgSpec ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym
      c.rt c.S 16) :
    ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : a39.rs.take 6 = baseRs := rfl
  have henv : (a39.envAt c.k g s.data).vars = g := rfl
  have hb := hA.p.1
  have hg := hA.p.2
  refine At2.walk hp hA wB39 ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact (b39_fg h hfg hA hm hc hpc).bind fun s2 h2 ↦ kF _ s2 h2
  · -- No name, no byte: to `c56`.
    have hn : c.A.names = [] :=
      (names_nil_iff h hg).mp ((cnd0n hc.2.1).mpr rfl)
    refine kC _ s1 (edge_step h hrs hA hb hm hpc (B := c56) (σs := σZ) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 _ ↦ ?_)
    have h30 : gOf σZ (a39.envAt c.k g s.data) 30 = 0#64 := rfl
    have h31 : gOf σZ (a39.envAt c.k g s.data) 31 = 8#64 := rfl
    have h32 : gOf σZ (a39.envAt c.k g s.data) 32 = 0#64 := rfl
    refine ⟨by rw [h30]; exact hb1, ?_, ga_keep henv (fun j h1 h2 ↦ by
      interval_cases j <;> rfl) hg⟩
    rw [hn]
    refine ⟨by simp [h32], by simp [h30, hn], Nat.zero_le _, by simp [h30],
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hm ↦ absurd hm List.not_mem_nil⟩
  · -- No name and a byte: dead.
    exfalso
    have hn : c.A.names = [] := (names_nil_iff h hg).mp ((cnd0n hc.2.1).mpr rfl)
    have h0 : g 106 = 0#64 := by rw [g106 hg, tot_nil hn]
    exact absurd ((cnd0 hc.1).mp h0) (by decide)

/-! ## From `fgR` -/

/-- A shift by `3` of a count below `2 ^ 32`. -/
theorem shl3 {n : Nat} (hn : n < 2 ^ 32) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * (n - 0)) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  have h64 : n < 2 ^ 64 := lt64_of_lt32 hn
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h64, show 8 * (n - 0) = n * 2 ^ 3 by omega]

/-- **`fgR`'s walk**: the error to `retS`, `ALLOC_FAILED`; the block to `x43`, no name stored. -/
theorem stepFgR (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop}
    (kX : ∀ g s, AtS c x43 (PL44 c 0) g s → Eventually (step1 Host.exe) Q s)
    (kR : ∀ g s, AtS c retS (PRet c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c fgR (PFgR c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : fgR.rs.take 6 = baseRs := rfl
  obtain ⟨hn0, hg, new, hb, hres⟩ := hA.p
  have henv : (fgR.envAt c.k g s.data).vars = g := rfl
  have hlt32 : c.A.names.length < 2 ^ 32 := (area_ok h (j := 4) (by decide)).1
  have hlt := cnt_lt h (j := 4) (by decide)
  refine At2.walk hp hA wFgR ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The block: to `x43`.
    obtain ⟨h125, hroom, rfl⟩ : g 125 = 0#64 ∧ 16 * c.A.names.length + 8 ≤ 2 ^ 63 ∧
        new = [(g 126, 16 * c.A.names.length)] := by
      rcases hres with ⟨h1, -⟩ | h0
      · have e : ((SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 125)) (.lit 1)).not).eval
            (fgR.envAt c.k g s.data) = false := by
          simp only [SBool.eval, Sym.eval, henv, h1]
          decide
        exact absurd (e.symm.trans hc.1) (by decide)
      · exact h0
    refine kX _ s1 (edge_step h hrs hA hb hm hpc (B := x43) (σs := σX) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hb1 _ ↦ ?_)
    have h30 : gOf σX (fgR.envAt c.k g s.data) 30 = BitVec.ofNat 64 c.A.names.length := g108 hg
    have h31 : gOf σX (fgR.envAt c.k g s.data) 31 = g 126 := rfl
    have hv : vecBlock 16 c.A.names.length (gOf σX (fgR.envAt c.k g s.data) 31).toNat =
        [(g 126, 16 * c.A.names.length)] := by
      rw [h31]
      simp [vecBlock, hn0]
    refine ⟨Nat.pos_of_ne_zero hn0, by rw [hv]; exact hb1, ⟨by rw [h30, toNat_ofNat_lt (show c.A.names.length < 2 ^ 64 from hlt)],
      hroom, rfl, rfl, ?_, ?_, fun j hj ↦ absurd hj (by simp), fun i hi ↦ absurd hi (by simp)⟩,
      ?_, ga_keep henv (fun j h1 h2 ↦ by interval_cases j <;> rfl) hg⟩
    · show BinOp.apply .shl .W64 (g 108) (BitVec.ofNat 64 3) = _
      rw [g108 hg]
      exact shl3 hlt32
    · show g 107 = _
      rw [hg.2 3 (by decide)]
      rfl
    · show g 106 = _
      rw [g106 hg]
      rfl
  · -- The error: to `retS`.
    have hnew : new = [] := by
      rcases hres with ⟨-, hn, -⟩ | ⟨h0, -⟩
      · exact hn
      · have e : ((SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 125)) (.lit 1)).not).eval
            (fgR.envAt c.k g s.data) = true := by
          simp only [SBool.eval, Sym.eval, henv, h0]
          decide
        exact absurd (e.symm.trans hc.1) (by decide)
    have hrf : Host.refuses := by
      rcases hres with ⟨-, -, hrf⟩ | ⟨h0, -⟩
      · exact hrf
      · have e : ((SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 125)) (.lit 1)).not).eval
            (fgR.envAt c.k g s.data) = true := by
          simp only [SBool.eval, Sym.eval, henv, h0]
          decide
        exact absurd (e.symm.trans hc.1) (by decide)
    subst hnew
    exact kR _ s1 (edge_step h hrs hA hb hm hpc (B := retS) (σs := [(29, .lit 4)]) (p := 6)
      (lim := dirty0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      fun hb1 _ ↦ ⟨[false], ProverAsm.Model.Shim.allocFailed, ⟨leads_names_fail h, fun _ ↦ hrf⟩, rfl, by decide, hb1⟩)

/-! ## From `x43` -/

/-- **The input's byte count `j`**: its eight bytes in the input's areas, data memory at the entry,
not wrapping; the word name `j`'s byte count. -/
theorem nl_word (h : SHyp c) (hn0 : c.A.names.length ≠ 0) {j : Nat} (hj : j < c.A.names.length) :
    NoWrap (BitVec.ofNat 64 (c.pNL + 8 * j)) 8 ∧
      (∀ i < 8, c.R (BitVec.ofNat 64 (c.pNL + 8 * j) + BitVec.ofNat 64 i) ∧
        (c.m0.dmem.get? (BitVec.ofNat 64 (c.pNL + 8 * j) + BitVec.ofNat 64 i)).isSome) ∧
      wordOf c.m0.dmem (BitVec.ofNat 64 (c.pNL + 8 * j)) 8 = c.sz j := by
  obtain ⟨-, hws⟩ := h.input.2.2.2.2.2.2.1
  obtain ⟨-, -, hlen, hw⟩ := hws hn0
  have hjl : j < (c.A.names.map (·.toUTF8.size)).length := by simpa using hj
  have hwj := hw j hjl
  have ha : at' (BitVec.ofNat 64 c.pNL) (8 * j) = BitVec.ofNat 64 (c.pNL + 8 * j) := by
    rw [at', ← BitVec.ofNat_add]
  rw [ha] at hwj
  have hpt : c.pNL < 2 ^ 64 := ptr_lt h (j := 4) (by decide)
  simp only [List.length_map] at hlen
  rw [toNat_ofNat_lt hpt] at hlen
  refine ⟨?_, fun i hi ↦ ⟨hwj.2.2 i (by simp [leBytes]; omega), ?_⟩, ?_⟩
  · unfold NoWrap
    generalize hN : (2 : Nat) ^ 64 = N at hlen ⊢
    have hle : c.pNL + 8 * j + 8 ≤ N := by
      have : 8 * j + 8 ≤ 8 * c.A.names.length := by omega
      omega
    rw [BitVec.toNat_ofNat, ← hN]
    rw [← hN] at hle
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hwj.2.1 i (by simp [leBytes]; omega)]
    rfl
  · rw [natAt_wordOf hwj, SC.sz, List.getD_eq_getElem _ _ hjl]

/-- **The names' loop's facts in memory** that agrees on the buffer's first `j` slots and on the
input's areas. -/
theorem NamesJ.frame {d d' : DataMem} {g : Nat → BitVec 64} {j : Nat} (hN : NamesJ c d g j)
    (hag : AgreeAt d d' (g 31) (16 * j))
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d'.get? p = d.get? p) :
    NamesJ c d' g j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hat, hin⟩ := hN
  have hlen : (c.A.names.take j).length ≤ j := List.length_take_le _ _
  have hf : ∀ i, i < (c.A.names.take j).length →
      fieldOf d' (g 31 + BitVec.ofNat 64 (16 * i)) 0 = fieldOf d (g 31 + BitVec.ofNat 64 (16 * i)) 0 :=
    fun i hi ↦ (hag.shift (o := 16 * i) (m := 16) (by omega)).field (by omega)
  refine ⟨h1, h2, h3, h4, h5, h6, NamesAt.frame hat (hag.mono (by omega)) fun i hi t ht ↦ ?_,
    fun i hi t ht ↦ ?_⟩
  · obtain ⟨hRt, hmt⟩ := hin i hi t (ProverAsm.Model.Shim.length_toUTF8_toList _ ▸ ht)
    exact hR _ hRt hmt
  · rw [hf i hi]
    exact hin i hi t ht

/-- Into `l44`: byte count `j`'s address, region 6. -/
def σL : List (Nat × Sym) := [(128, .bin .add .W64 (.var 109) (.bin .mul .W64 (.var 120) (.lit 8)))]

/-- Byte count `j`'s address, from the ghosts, `x` the index `j`. -/
theorem nl_addr {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64} (hn0 : c.A.names.length ≠ 0)
    (hg : GA c 8 8 g) (h120 : x = BitVec.ofNat 64 j) :
    BinOp.apply .add .W64 (g 109) (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) =
      BitVec.ofNat 64 (c.pNL + 8 * j) := by
  have h109 : g 109 = BitVec.ofNat 64 c.pNL := by
    rw [show g 109 = g (101 + 2 * 4) from rfl, hg.2 4 (by decide)]
    simp [SC.aptr, areaPtr, SC.cnt, SC.ptr, hdrW, hn0]
  simp only [BinOp.apply, low_W64, ext_W64, h109, h120]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm j 8]

/-- **Into `l44`** from a leaf at name `j`, writing the frame, `res`, the output's words or the
blocks `start` owns (`limH`); region 6 byte count `j`: its facts at the cut. -/
theorem into_l44 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data) (hpc : s1.pc = Host.addrOf (c.k + l44.i))
    {σs : List (Nat × Sym)} {limH : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A l44 6 S (dirty0 ++ limH) = true) (hlim : limOk A dirty0 = true)
    (hcv : (A.dirty ++ dirty0).all (covered σs [] A l44) = true)
    {todo : List HeapBlock} (hb : SBase c todo s.data)
    (hlimH : ∀ a, InLim (A.envAt c.k g s.data) limH a → InTodo todo a) {j : Nat}
    (hj : j < c.A.names.length)
    (h128 : gOf σs (A.envAt c.k g s.data) 128 = BitVec.ofNat 64 (c.pNL + 8 * j))
    (hal : (Sym.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 120) (.lit 8))).eval
      (l44.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data) =
        gOf σs (A.envAt c.k g s.data) 128)
    (hP : SBase c todo s1.data →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) (dirty0 ++ limH) a →
        s1.data.dmem.get? a = s.data.dmem.get? a) →
      PL44 c j (gOf σs (A.envAt c.k g s.data)) s1.data) :
    AtS c l44 (PL44 c j) (gOf σs (A.envAt c.k g s.data)) s1 := by
  have hn0 : c.A.names.length ≠ 0 := by omega
  obtain ⟨hnw, hR, -⟩ := nl_word h hn0 hj
  have hw : writesWithin S (dirty0 ++ limH) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := (leaf_heap h hA hm hw hb fun a ha ↦
    (inLim_append.mp ha).imp (writable_lim h h.got hrs hA.fixed hlim) (hlimH a)).2.1
  have hσ : σs.all (fun q ↦ decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1
  have hfx : Fixed c.m0 fsz (gOf σs (A.envAt c.k g s.data)) :=
    hA.fixed.of_low fun j hj ↦ by simp only [gOf, fixed_sv hσ hj]; rfl
  refine edge_heap h hrs hA hb hm hpc hok hlim hlimH hcv ?_ (fun q hq ↦ ?_)
    (fun q hq ↦ by cases hq) hP
  · refine fresh2_R h rfl rfl (by decide) ⟨by decide, by decide, by decide⟩ (by decide) hfx hk
      (b := BitVec.ofNat 64 (c.pNL + 8 * j)) (n := 8) ?_ (by decide) hnw hR
    show some (gOf σs (A.envAt c.k g s.data) 128, 8) = _
    rw [h128]
  · simp only [l44, mk, List.mem_singleton] at hq
    subst hq
    show _ = (l44.envAt c.k (gOf σs (A.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 8) (b := gOf σs (A.envAt c.k g s.data) 128) rfl,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    exact hal

/-- **`x43`'s walk**: the buffer's pointer, in two halves, a word; to `l44`. -/
theorem stepX43 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop} {j : Nat}
    (kL : ∀ g s, AtS c l44 (PL44 c j) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c x43 (PL44 c j) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : x43.rs.take 6 = baseRs := rfl
  obtain ⟨hj, hb, hN, h123, hg⟩ := hA.p
  have hb0 : (x43.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have hbytes : ∀ i < 8, (x43.envAt c.k g s.data).mem0.get?
      ((x43.envAt c.k g s.data).base 0 + BitVec.ofNat 64 (slot 104 + i)) =
        some (byteOf ((Sym.var 31).eval (x43.envAt c.k g s.data)) i) := by
    have hlo := hA.m.known ⟨0, slot 104, 4, .un .trunc .W32 (.var 31)⟩ (by decide +kernel)
    have hhi := hA.m.known ⟨0, slot 108, 4, .un .trunc .W32 (.bin .shr .W64 (.var 31) (.lit 32))⟩
      (by decide +kernel)
    intro i hi
    rw [← addr2]
    refine halves_bytes (x43.envAt c.k g s.data) (fun i hi ↦ ?_) (fun i hi ↦ ?_) i hi
    · rw [addr2]
      exact hlo i hi
    · rw [addr2, show slot 104 + (4 + i) = slot 108 + i by simp only [slot]; omega]
      exact hhi i hi
  have hm0 := hA.m.withKnownBytes hbytes
  refine walk_then hp wX43 hA.wf ⟨trivial, trivial⟩ hA.pc hm0
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hn0 : c.A.names.length ≠ 0 := by omega
  have h128 : gOf σL (x43.envAt c.k g s.data) 128 = BitVec.ofNat 64 (c.pNL + 8 * j) :=
    nl_addr hn0 hg hN.2.2.1
  refine kL _ s1 (into_l44 h hrs hA hm hpc (limH := []) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hb (fun a ⟨q, hq, _⟩ ↦ by cases hq) hj h128 rfl
    fun hb1 hsame ↦ ⟨hj, hb1, hN.frame (fun i hi ↦ ?_) fun p hRp hmp ↦ ?_, h123,
      ga_keep rfl (fun j h1 h2 ↦ by interval_cases j <;> rfl) hg⟩)
  · have hbt : (BitVec.ofNat 64 (g 31).toNat, 16 * c.A.names.length) ∈
        vecBlock 16 c.A.names.length (g 31).toNat := by simp [vecBlock, hn0]
    have := todo_same h hrs hA hb (by decide +kernel) hsame hbt (i := i) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · rw [hb1.2.2.1 p hRp hmp, hb.2.2.1 p hRp hmp]

/-! ## From `l44` -/

/-- `from_utf8`'s result's words at `16(%rsp)`. -/
def u8M : List (Nat × Nat × Nat) := [(0, 24, 130), (0, 32, 131), (0, 40, 132)]

/-- Past name `j`'s byte count: the count (ghost 129), the bytes left past it (133). -/
def σU : List (Nat × Sym) := [(129, .load 6 0 8), (133, .bin .sub .W64 (.var 123) (.load 6 0 8))]

/-- The names' bytes' count below `2 ^ 32`. -/
theorem tot_lt (h : SHyp c) : c.tot < 2 ^ 32 := (area_ok h (j := 3) (by decide)).1

/-- **Name `j`'s bytes at the entry**, from the names' bytes' pointer as `start` keeps it: in the
input's areas, data memory, not wrapping. -/
theorem name_bytes (h : SHyp c) {j : Nat} (hj : j < c.A.names.length) :
    NoWrap (BitVec.ofNat 64 (c.aptr 3 + c.off j)) (c.sz j) ∧ ∀ t < c.sz j,
      c.R (BitVec.ofNat 64 (c.aptr 3 + c.off j) + BitVec.ofNat 64 t) ∧
      c.m0.dmem.get? (BitVec.ofNat 64 (c.aptr 3 + c.off j) + BitVec.ofNat 64 t) =
        c.A.names[j].toUTF8.toList[t]? := by
  have hle := c.off_sz_le hj
  by_cases h0 : c.tot = 0
  · have hs : c.sz j = 0 := by omega
    rw [hs]
    refine ⟨?_, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    unfold NoWrap
    have := (BitVec.ofNat 64 (c.aptr 3 + c.off j)).isLt
    omega
  · have hNB := h.input.2.2.2.2.2.1
    obtain ⟨-, hne⟩ := hNB
    have hne' : ProverAsm.Statement.nameBytes c.A.names ≠ [] := fun he ↦ h0 (by
      unfold SC.tot; rw [he]; rfl)
    obtain ⟨-, hlen, hbs, hR⟩ := hne hne'
    have hap : c.aptr 3 = c.pNB := by
      show areaPtr (c.ptr 3) (c.cnt 3) (if 3 = 3 then 1 else 8) = c.pNB
      rw [show c.cnt 3 = c.tot from rfl, show c.ptr 3 = c.pNB from rfl]
      simp [areaPtr, h0]
    rw [hap]
    have hpt : c.pNB < 2 ^ 64 := ptr_lt h (j := 3) (by decide)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · unfold NoWrap
      unfold SC.tot at hle
      rw [BitVec.toNat_ofNat]
      generalize hN : (2 : Nat) ^ 64 = N at hlen ⊢
      have := Nat.mod_le (c.pNB + c.off j) N
      omega
    · have hk : c.off j + t < (ProverAsm.Statement.nameBytes c.A.names).length := by
        unfold SC.tot at hle; omega
      have ha : BitVec.ofNat 64 (c.pNB + c.off j) + BitVec.ofNat 64 t =
          BitVec.ofNat 64 c.pNB + BitVec.ofNat 64 (c.off j + t) := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
      rw [ha]
      refine ⟨hR _ hk, ?_⟩
      rw [hbs _ hk, ← nameBytes_get c hj (by rw [← c.sz_eq hj]; exact ht),
        List.getElem?_eq_getElem hk]

/-- Each name has fewer than `2 ^ 63` bytes: the names' area has fewer than `2 ^ 32`. -/
theorem names_lt (h : SHyp c) : ∀ n ∈ c.A.names, n.toUTF8.size < 2 ^ 63 := fun n hn ↦ by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
  have h1 := c.off_sz_le hj
  have h2 := c.sz_eq hj
  rw [ProverAsm.Model.Shim.length_toUTF8_toList] at h2
  have h3 := (area_ok h (j := 3) (by decide)).1
  change c.tot < _ at h3
  omega

/-- `NamesJ` for ghosts that agree on its own. -/
theorem NamesJ.congr {d : DataMem} {g g' : Nat → BitVec 64} {j : Nat} (hN : NamesJ c d g j)
    (he : ∀ k, k = 30 ∨ k = 31 ∨ (120 ≤ k ∧ k ≤ 124) → g' k = g k) : NamesJ c d g' j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hN
  rw [← he 31 (by omega)] at h7 h8
  exact ⟨by rw [he 30 (by omega)]; exact h1, h2, by rw [he 120 (by omega)]; exact h3,
    by rw [he 121 (by omega)]; exact h4, by rw [he 122 (by omega)]; exact h5,
    by rw [he 124 (by omega)]; exact h6, h7, h8⟩

/-- `GA` for ghosts that agree on its own. -/
theorem GA.congr {g g' : Nat → BitVec 64} (hg : GA c 8 8 g)
    (he : ∀ k, 100 ≤ k → k < 116 → g' k = g k) : GA c 8 8 g' :=
  ⟨fun j hj ↦ by rw [he _ (by omega) (by omega)]; exact hg.1 j hj,
    fun j hj ↦ by rw [he _ (by omega) (by omega)]; exact hg.2 j hj⟩

/-- **`l44`'s walk**: name `j`'s byte count within the bytes left (the other side dead);
`from_utf8` on its bytes, to `u8R`. -/
theorem stepL44 (h : SHyp c) (hp : Placed code c.k) (hu8 : FromUtf8Spec c.S) (hS : 88 ≤ c.S)
    {Q : MachineState → Prop} {j : Nat}
    (kU : ∀ g s, AtS c u8R (PU8R c j) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c l44 (PL44 c j) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : l44.rs.take 6 = baseRs := rfl
  obtain ⟨hj, hb, hN, h123, hg⟩ := hA.p
  have hn0 : c.A.names.length ≠ 0 := by omega
  obtain ⟨-, hRN, hwordN⟩ := nl_word h hn0 hj
  have htot := tot_lt h
  have hle := c.off_sz_le hj
  have hb6 : (l44.envAt c.k g s.data).base 6 = BitVec.ofNat 64 (c.pNL + 8 * j) := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 120) (.lit 8))) 6 0
      (by decide)
    have e : (Sym.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 120) (.lit 8))).eval
        (l44.envAt c.k g s.data) = BitVec.ofNat 64 (c.pNL + 8 * j) := nl_addr hn0 hg hN.2.2.1
    rw [e, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    exact hal.symm
  have hload : (l44.envAt c.k g s.data).load 6 0 8 = BitVec.ofNat 64 (c.sz j) := by
    rw [load8, hb6]
    show BitVec.ofNat 64 (wordOf s.data.dmem (BitVec.ofNat 64 (c.pNL + 8 * j) + BitVec.ofNat 64 0) 8) = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      ProverX64V3Clmul.Shim.wordOf_congr fun i hi ↦ hb.2.2.1 _ (hRN i hi).1 (hRN i hi).2, hwordN]
  have hszlt : c.sz j < 2 ^ 64 := by omega
  have hoff : c.tot - c.off j < 2 ^ 64 := by omega
  refine At2.walk hp hA wL44 ⟨trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Past the bytes left: dead.
    exfalso
    have hu := condUlt hc.1
    rw [show (Sym.var 123).eval (l44.envAt c.k g s.data) = g 123 from rfl,
      show (Sym.load 6 0 8).eval (l44.envAt c.k g s.data) = (l44.envAt c.k g s.data).load 6 0 8
        from rfl, h123, hload] at hu
    simp only [BitVec.ult, toNat_ofNat_lt hszlt, toNat_ofNat_lt hoff, decide_eq_true_eq] at hu
    omega
  · -- `from_utf8` on name `j`'s bytes.
    have hw : writesWithin wL44.S1 dirty0 = true := by decide +kernel
    obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
    obtain ⟨hdf1, ⟨σ, hn, ht, hlv, hth⟩, hin1, hhole1, hag1⟩ := hb1
    have hrsp : rspOf s1.data = c.base := by
      have := leaf_ptr0 (A := l44) rfl hA.fixed hm (r := .rsp) (o := 0) (by decide +kernel)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact this
    have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 :=
      leaf_ptr0 rfl hA.fixed hm (r := .rdi) (o := 24) (by decide +kernel)
    have hrsi : reg s1.data .rsi = BitVec.ofNat 64 (c.aptr 3 + c.off j) :=
      (hm.regs .rsi (.var 124) (by decide +kernel)).trans hN.2.2.2.2.2.1
    have hrdx : reg s1.data .rdx = BitVec.ofNat 64 (c.sz j) :=
      (hm.regs .rdx (.load 6 0 8) (by decide +kernel)).trans hload
    have := h.rsp
    have hbt := SC.base_toNat h
    have hfsz : fsz = 976 := rfl
    obtain ⟨hmo, hnwo, hapo, hno, hgo⟩ :=
      objFrame h hn hk1 hrsp (o := 24) (n := 24) (by decide) (by decide) (by decide)
    obtain ⟨hnwb, hbyt⟩ := name_bytes h hj
    have hsz := c.sz_eq hj
    have hpre : FromUtf8Pre c.S c.A.names[j].toUTF8.toList s1.data := by
      have hout : out s1.data = c.base + BitVec.ofNat 64 24 := hrdi
      refine ⟨hdf1, (rtpre_of h hn hk1 hrsp).1, by omega, by rw [hout]; exact hmo, by rw [hout]; exact hnwo,
        by rw [hout]; exact hapo, fun t htl ↦ ?_, by rw [hrdx, toNat_ofNat_lt hszlt, hsz],
        by rw [← hsz]; omega,
        by rw [hrsi, ← hsz]; exact hnwb, fun hne ↦ ?_,
        utf8At h hrs rfl hA hb hm hw (by decide +kernel) hrsp⟩
      · rw [hrsi]
        obtain ⟨hR, hget⟩ := hbyt t (by rw [hsz]; exact htl)
        rw [hin1 _ hR (by rw [hget, List.getElem?_eq_getElem htl]; rfl), hget,
          List.getElem?_eq_getElem htl]
      · rw [hrsi]
        have hpos : 0 < c.sz j := by
          rw [hsz]; exact List.length_pos_iff.mpr hne
        rw [hrsp, ← hsz]
        have hsb : (c.base - BitVec.ofNat 64 c.S).toNat = c.base.toNat - c.S := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        refine apart_of_bytes hnwb (by unfold NoWrap; omega) hpos (by omega) fun i hi hin ↦ ?_
        obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwb hin
        refine (h.areas _ (hbyt t ht').1).2.1 ?_
        rw [← he, ← stack_scratch h, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), hsb]
        omega
    have hheld : ∀ r b n, 6 ≤ r → (l44.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
        c.Held (b + BitVec.ofNat 64 i) := fun r b n h6 hr i hi ↦ by
      have hr7 : r < 7 := regions_lt hr
      have hr6 : r = 6 := by omega
      subst hr6
      have e6 : (l44.envAt c.k g s.data).regions[6]? = some (g 128, 8) := rfl
      rw [e6] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
      have hg128 : g 128 = BitVec.ofNat 64 (c.pNL + 8 * j) := (Env.base_eq e6).symm.trans hb6
      rw [hg128]
      obtain ⟨hR, hm0⟩ := hRN i hi
      exact held_of h hm0 (h.areas _ hR).1 (h.areas _ hR).2.1 fun hsm ↦ (h.sm _ hsm).2.2.2.2.1 hR
    refine (call_step h hrs rfl hA hheld hm hpc (todo := vecBlock 16 c.A.names.length (g 31).toNat)
      hn hth hk1 hrsp (hu8 _) hpre rfl (σs := σU) (res := []) (resM := u8M) (lim := dirty0)
      (clim := [(0, 24, 48)]) (G := fun _ ↦ False) (fun _ h ↦ h.elim) (by decide +kernel)
      (by decide) rfl rfl (by decide +kernel) fun s2 hq ↦ ?_).bind fun s2 h2 ↦ kU _ s2 h2
    obtain ⟨hsv, hdf2, hso, hhole2, hiff, hval⟩ := hq
    have hWF : ∀ a, InRange (reg s1.data .rdi) 24 a → InRange c.base (fsz + 8) a := fun a ha ↦
      inFrameOf h (o := 24) (n := 24) (by decide) (by decide) (by rw [← hrdi]; exact ha)
    have hrp : RtPost c.rt c.S σ σ (InRange (reg s1.data .rdi) 24) s1.data s2.data :=
      rtPost_pure h hn hk1 hrsp (fun a ha ↦ writable_inFrame h (hWF a ha)) hsv hso
    have hBelow : ∀ a, InRange (rspOf s1.data - BitVec.ofNat 64 c.S) c.S a → c.Below a :=
      fun a ha ↦ by rwa [hrsp] at ha
    have hkeep : ∀ a, ¬ InRange c.base (fsz + 8) a → ¬ c.Below a →
        s2.data.dmem.get? a = s1.data.dmem.get? a := fun a h1 h2 ↦
      hso a fun hx ↦ hx.elim (fun hx ↦ h1 (hWF a hx)) fun hx ↦ h2 (hBelow a hx)
    refine ⟨σ, _, hrp, fun a ha ↦ .inl ?_, fun a ha ↦ .inl ha,
      fun b hbm ↦ ⟨(ht.2 b hbm).1, fun i hi hwi ↦
        (held_inFrame h (hWF _ hwi)).not_fresh ((ht.2 b hbm).2.1 i hi)⟩, fun hn2 hth2 htt _ ↦ ?_⟩
    · refine ⟨(0, 24, 48), List.mem_singleton_self _, c.base, fsz + 8,
        base0 rfl hA.fixed s.data _, ?_⟩
      have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 :=
        toNat_add_ofNat _ _ (by omega)
      rw [hrdi, inRange_iff (by omega), hx] at ha
      exact ⟨by simp only; omega, by simp only; omega⟩
    -- The runtime as before, the input's areas, the hole, the buffer.
    have hR2 : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → s2.data.dmem.get? p = c.m0.dmem.get? p :=
      fun p hp hm0 ↦ by
        rw [hkeep p (fun hf ↦ (h.areas p hp).2.1 (frame_scratch h hf))
          fun hb' ↦ (h.areas p hp).2.1 ((stack_scratch h).mp (below_stack h hb'))]
        exact hin1 p hp hm0
    have hbt31 : (BitVec.ofNat 64 (g 31).toNat, 16 * c.A.names.length) ∈
        vecBlock 16 c.A.names.length (g 31).toNat := by simp [vecBlock, hn0]
    have hbuf : AgreeAt s.data.dmem s2.data.dmem (g 31) (16 * j) := fun i hi ↦ by
      have hfr := (ht.2 _ hbt31).2.1 i (by simp only; omega)
      have h1 := todo_same h hrs hA hb (by decide +kernel) hsame hbt31 (i := i) (by simp only; omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hfr h1
      rw [hkeep _ (fun hf ↦ (held_inFrame h hf).not_fresh hfr) fun hb' ↦ below_not_fresh h hb' hfr, h1]
    have hgk : ∀ k, k ≠ 129 → k ≠ 133 → k ≠ 130 → k ≠ 131 → k ≠ 132 →
        gC σU [] u8M (l44.envAt c.k g s.data) s2.data k = g k := fun k h1 h2 h3 h4 h5 ↦ by
      rw [gCsv rfl (by simp [u8M]; omega)]
      unfold sv
      rw [lookupNone (by simp [σU]; omega)]
      rfl
    have hb0 : (l44.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
    have hmap2 : ∀ o, o + 8 ≤ fsz + 8 → Mapped s2.data.dmem (c.base + BitVec.ofNat 64 o) 8 :=
      fun o ho i hi ↦ by
        rw [addr_add]
        exact hsv.2 _ (hk1.getRt (held_frame h (by omega)).2.1 (held_frame h (by omega)).1)
    have hfield : ∀ k, k < 3 → gC σU [] u8M (l44.envAt c.k g s.data) s2.data (130 + k) =
        BitVec.ofNat 64 (fieldOf s2.data.dmem (reg s1.data .rdi) k) := fun k hk ↦ by
      rw [hrdi]
      unfold fieldOf
      rw [addr_add, ← wordEq (hmap2 (24 + 8 * k) (by omega))]
      interval_cases k
      all_goals
        show word _ ((l44.envAt c.k g s.data).base 0 + _) = _
        rw [hb0]
    have hvalid : fieldOf s2.data.dmem (out s1.data) 0 = 0 :=
      hiff.mpr (by rw [ProverAsm.Model.Shim.fromUTF8?_toList]; rfl)
    obtain ⟨hf1, hf2⟩ := hval hvalid
    refine ⟨hj, ⟨hdf2, ⟨σ, hn2, TodoOk.self (htt (TodoOk.self ht)), hlv, hth2⟩, hR2,
      hhole1.trans hhole2, agree_post h hn hrsp hrp
        (fun a ha ↦ .inl (writable_inFrame h (hWF a ha))) hag1⟩,
      (hN.frame hbuf fun p hp hm0 ↦ by rw [hR2 p hp hm0, hb.2.2.1 p hp hm0]).congr fun k hk ↦
        hgk k (by omega) (by omega) (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_,
      hg.congr fun k h1 h2 ↦ hgk k (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · show (Sym.load 6 0 8).eval (l44.envAt c.k g s.data) = _
      exact hload
    · show BinOp.apply .sub .W64 (g 123) ((l44.envAt c.k g s.data).load 6 0 8) = _
      rw [h123, hload]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_sub_ofNat_of_le _ _ hszlt (by omega)]
    · rw [hfield 0 (by decide), show reg s1.data .rdi = out s1.data from rfl, hvalid]
    · rw [hfield 1 (by decide), show reg s1.data .rdi = out s1.data from rfl, hf1, hrsi,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [hfield 2 (by decide), show reg s1.data .rdi = out s1.data from rfl, hf2, hsz]


/-! ## A name stored -/

/-- **The first `j + 1` names in the buffer at `p`**: the first `j` as before (the buffer's first
`16 j` bytes and the input's areas as before), name `j`'s `&str` in slot `j`. -/
theorem names_snoc (h : SHyp c) {d d' : DataMem} {p : BitVec 64} {j : Nat}
    (hj : j < c.A.names.length) (hat : NamesAt d p (c.A.names.take j))
    (hin : ∀ i (h : i < (c.A.names.take j).length), ∀ t < (c.A.names.take j)[i].toUTF8.size,
      c.R (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * i)) 0) + BitVec.ofNat 64 t) ∧
        (c.m0.dmem.get? (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * i)) 0) +
          BitVec.ofNat 64 t)).isSome)
    (hag : AgreeAt d d' p (16 * j))
    (hRd : ∀ q, c.R q → (c.m0.dmem.get? q).isSome → d.get? q = c.m0.dmem.get? q)
    (hR : ∀ q, c.R q → (c.m0.dmem.get? q).isSome → d'.get? q = c.m0.dmem.get? q)
    (hf0 : BitVec.ofNat 64 (fieldOf d' (p + BitVec.ofNat 64 (16 * j)) 0) =
      BitVec.ofNat 64 (c.aptr 3 + c.off j))
    (hf1 : fieldOf d' (p + BitVec.ofNat 64 (16 * j)) 1 = c.sz j) :
    NamesAt d' p (c.A.names.take (j + 1)) ∧
      ∀ i (h : i < (c.A.names.take (j + 1)).length), ∀ t < (c.A.names.take (j + 1))[i].toUTF8.size,
        c.R (BitVec.ofNat 64 (fieldOf d' (p + BitVec.ofNat 64 (16 * i)) 0) + BitVec.ofNat 64 t) ∧
          (c.m0.dmem.get? (BitVec.ofNat 64 (fieldOf d' (p + BitVec.ofNat 64 (16 * i)) 0) +
            BitVec.ofNat 64 t)).isSome := by
  obtain ⟨hnwb, hbyt⟩ := name_bytes h hj
  have hsz := c.sz_eq hj
  have hlj : (c.A.names.take j).length = j := List.length_take_of_le (by omega)
  have hlj1 : (c.A.names.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
  have hb : ∀ i (hi : i < (c.A.names.take j).length), ∀ t < (c.A.names.take j)[i].toUTF8.toList.length,
      d'.get? (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * i)) 0) + BitVec.ofNat 64 t) =
        d.get? (BitVec.ofNat 64 (fieldOf d (p + BitVec.ofNat 64 (16 * i)) 0) + BitVec.ofNat 64 t) :=
    fun i hi t ht ↦ by
      obtain ⟨hRt, hmt⟩ := hin i hi t (ProverAsm.Model.Shim.length_toUTF8_toList _ ▸ ht)
      rw [hR _ hRt hmt, hRd _ hRt hmt]
  have hat' := NamesAt.frame hat (hag.mono (by omega)) hb
  have hfj : ∀ i, i < j → fieldOf d' (p + BitVec.ofNat 64 (16 * i)) 0 =
      fieldOf d (p + BitVec.ofNat 64 (16 * i)) 0 :=
    fun i hi ↦ (hag.shift (o := 16 * i) (m := 16) (by omega)).field (by omega)
  refine ⟨fun i hi ↦ ?_, fun i hi t ht ↦ ?_⟩
  · rw [hlj1] at hi
    by_cases hij : i < j
    · have := hat' i (by rw [hlj]; exact hij)
      simp only [List.getElem_take] at this ⊢
      exact this
    · have hi' : i = j := by omega
      subst hi'
      simp only [List.getElem_take]
      refine ⟨by rw [hf1, hsz, ProverAsm.Model.Shim.length_toUTF8_toList], ?_, ?_⟩
      · rw [hf0]
        intro t ht
        obtain ⟨hRt, hget⟩ := hbyt t (by rw [hsz]; exact ht)
        rw [hR _ hRt (by rw [hget, List.getElem?_eq_getElem ht]; rfl), hget,
          List.getElem?_eq_getElem ht]
      · rw [hf0, ← ProverAsm.Model.Shim.length_toUTF8_toList, ← hsz]
        exact hnwb
  · rw [hlj1] at hi
    by_cases hij : i < j
    · rw [hfj i hij]
      exact hin i (by rw [hlj]; exact hij) t (by simpa only [List.getElem_take] using ht)
    · have hi' : i = j := by omega
      subst hi'
      rw [hf0]
      simp only [List.getElem_take] at ht
      have ht' : t < c.A.names[i].toUTF8.toList.length := by
        rw [ProverAsm.Model.Shim.length_toUTF8_toList]; exact ht
      obtain ⟨hRt, hget⟩ := hbyt t (by rw [hsz]; exact ht')
      exact ⟨hRt, by rw [hget, List.getElem?_eq_getElem ht']; rfl⟩

/-- **The names' loop's facts past name `j`**: `names_snoc`, the ghosts one name on. -/
theorem NamesJ.snoc (h : SHyp c) {d d' : DataMem} {g g' : Nat → BitVec 64} {j : Nat}
    (hj : j < c.A.names.length) (hN : NamesJ c d g j) (hag : AgreeAt d d' (g 31) (16 * j))
    (hRd : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d.get? p = c.m0.dmem.get? p)
    (hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d'.get? p = c.m0.dmem.get? p)
    (hf0 : BitVec.ofNat 64 (fieldOf d' (g 31 + BitVec.ofNat 64 (16 * j)) 0) =
      BitVec.ofNat 64 (c.aptr 3 + c.off j))
    (hf1 : fieldOf d' (g 31 + BitVec.ofNat 64 (16 * j)) 1 = c.sz j)
    (h30 : g' 30 = g 30) (h31 : g' 31 = g 31) (h120 : g' 120 = BitVec.ofNat 64 (j + 1))
    (h121 : g' 121 = BitVec.ofNat 64 (16 * (j + 1)))
    (h122 : g' 122 = BitVec.ofNat 64 (8 * (c.A.names.length - (j + 1))))
    (h124 : g' 124 = BitVec.ofNat 64 (c.aptr 3 + c.off (j + 1))) : NamesJ c d' g' (j + 1) := by
  obtain ⟨h1, h2, -, -, -, -, hat, hin⟩ := hN
  obtain ⟨ha, hi⟩ := names_snoc h hj hat hin hag hRd hR hf0 hf1
  exact ⟨by rw [h30]; exact h1, h2, h120, h121, h122, h124, by rw [h31]; exact ha,
    by rw [h31]; exact hi⟩

/-! ## From `u8R` -/

/-- The buffer's block. -/
theorem buf_mem {g : Nat → BitVec 64} (hn0 : c.A.names.length ≠ 0) :
    (g 31, 16 * c.A.names.length) ∈ vecBlock 16 c.A.names.length (g 31).toNat := by
  simp [vecBlock, hn0]

/-- The buffer, a block `start` owns, does not wrap. -/
theorem buf_nw {g : Nat → BitVec 64} {d : MachineData} (hn0 : c.A.names.length ≠ 0)
    (hb : SBase c (vecBlock 16 c.A.names.length (g 31).toNat) d) :
    NoWrap (g 31) (16 * c.A.names.length) := by
  obtain ⟨-, ⟨σ, hn, ht, -⟩, -⟩ := hb
  exact (hn.2.1.2.2 _ (ht.2 _ (buf_mem hn0)).1).2.1

/-- The buffer's bytes are fresh. -/
theorem buf_fresh {g : Nat → BitVec 64} {d : MachineData} (hn0 : c.A.names.length ≠ 0)
    (hb : SBase c (vecBlock 16 c.A.names.length (g 31).toNat) d) {i : Nat}
    (hi : i < 16 * c.A.names.length) : c.rc.Fresh (g 31 + BitVec.ofNat 64 i) := by
  obtain ⟨-, ⟨σ, -, ht, -⟩, -⟩ := hb
  exact (ht.2 _ (buf_mem hn0)).2.1 i hi

/-- **Slot `j` of the buffer**: in `start`'s block, not wrapping. -/
theorem slot_facts {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (hj : j < c.A.names.length)
    (hb : SBase c (vecBlock 16 c.A.names.length (g 31).toNat) d) :
    NoWrap (g 31 + BitVec.ofNat 64 (16 * j)) 16 ∧ ∀ i < 16,
      InTodo (vecBlock 16 c.A.names.length (g 31).toNat)
        (g 31 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 i) := by
  have hn0 : c.A.names.length ≠ 0 := by omega
  have hnw := buf_nw hn0 hb
  unfold NoWrap at hnw
  have e : (g 31 + BitVec.ofNat 64 (16 * j)).toNat = (g 31).toNat + 16 * j :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, fun i hi ↦ ⟨_, buf_mem hn0, ?_⟩⟩
  rw [addr2]
  exact inRange_of (show NoWrap (g 31) (16 * c.A.names.length) from hnw) (by omega)

/-- The `&str`'s slot: region 6 of `s48`. -/
def σS : List (Nat × Sym) := [(127, .bin .add .W64 (.var 31) (.var 121))]

/-- **`u8R`'s walk**: `from_utf8`'s `Ok` (its error dead), room for the name (`grow_one` dead), to
`s48`. -/
theorem stepU8R (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop} {j : Nat}
    (kS : ∀ g s, AtS c s48 (PU8R c j) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c u8R (PU8R c j) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  have hrs : u8R.rs.take 6 = baseRs := rfl
  obtain ⟨hj, hb, hN, h129, h133, h130, h131, h132, hg⟩ := hA.p
  have henv : (u8R.envAt c.k g s.data).vars = g := rfl
  have hn0 : c.A.names.length ≠ 0 := by omega
  refine At2.walk hp hA wU8R ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `from_utf8`'s error: dead.
    exfalso
    have e : ((SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 130)) (.lit 0)).not).eval
        (u8R.envAt c.k g s.data) = false := by
      simp only [SBool.eval, Sym.eval, henv, h130]
      decide
    exact absurd (e.symm.trans hc.1) (by decide)
  · -- To `s48`.
    have hw : writesWithin wU8R.S1 dirty0 = true := by decide +kernel
    obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw (by decide +kernel) hb
    obtain ⟨hnwS, hinS⟩ := slot_facts hj hb1
    have h127 : gOf σS (u8R.envAt c.k g s.data) 127 = g 31 + BitVec.ofNat 64 (16 * j) := by
      show BinOp.apply .add .W64 (g 31) (g 121) = _
      rw [hN.2.2.2.1]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hgk : ∀ k, k ≠ 127 → gOf σS (u8R.envAt c.k g s.data) k = g k := fun k hk ↦ by
      rw [gOfN (lookupNone (by simp [σS]; omega))]
      rfl
    refine kS _ s1 (edge_step h hrs hA hb hm hpc (B := s48) (σs := σS) (p := 6) (lim := dirty0)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fresh2_todo h rfl rfl hA rfl rfl (by decide) (fun k hk ↦ hgk k (by omega)) hb1
        (b := gOf σS (u8R.envAt c.k g s.data) 127) (n := 16) rfl (by decide)
        (by rw [h127]; exact hnwS) (by rw [h127]; exact hinS)) (fun q hq ↦ ?_)
      (fun q hq ↦ by cases hq) fun hb1' _ ↦ ?_)
    · simp only [s48, mk, List.mem_singleton] at hq
      subst hq
      show _ = (s48.envAt c.k (gOf σS (u8R.envAt c.k g s.data)) s1.data).base 6 +
        BitVec.ofInt 64 0
      rw [Env.base_eq (n := 16) (b := gOf σS (u8R.envAt c.k g s.data) 127) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      rfl
    · have hbuf : AgreeAt s.data.dmem s1.data.dmem (g 31) (16 * j) := fun i hi ↦ by
        have := todo_same h hrs hA hb (by decide +kernel) hsame (buf_mem hn0) (i := i)
          (by simp only; omega)
        exact this
      refine ⟨hj, hb1', (hN.frame hbuf fun p hp hm0 ↦ by
          rw [hb1'.2.2.1 p hp hm0, hb.2.2.1 p hp hm0]).congr fun k hk ↦ hgk k (by omega),
        by rw [hgk 129 (by decide)]; exact h129, by rw [hgk 133 (by decide)]; exact h133,
        by rw [hgk 130 (by decide)]; exact h130, by rw [hgk 131 (by decide)]; exact h131,
        by rw [hgk 132 (by decide)]; exact h132, hg.congr fun k h1 h2 ↦ hgk k (by omega)⟩
  · -- `grow_one`: no room for the name, dead.
    exfalso
    have he := condEq hc.1
    rw [show (Sym.var 120).eval (u8R.envAt c.k g s.data) = g 120 from rfl,
      show (Sym.var 30).eval (u8R.envAt c.k g s.data) = g 30 from rfl, hN.2.2.1] at he
    have h30 := hN.1
    rw [← he, toNat_ofNat_lt (show j < 2 ^ 64 by
      have := (area_ok h (j := 4) (by decide)).1
      have : c.A.names.length < 2 ^ 64 := lt64_of_lt32 this
      omega)] at h30
    omega

/-! ## From `s48` -/

/-- Past name `j`: `j + 1`, `16 (j + 1)`, `8 (n - j - 1)`, the bytes' pointer and the bytes left
past it, byte count `j + 1`'s address. -/
def σN : List (Nat × Sym) :=
  [(120, .bin .add .W64 (.var 120) (.lit 1)), (121, .bin .add .W64 (.lit 16) (.var 121)),
    (122, .bin .add .W64 (.lit 18446744073709551608) (.var 122)),
    (124, .bin .add .W64 (.var 129) (.var 124)), (123, .var 133),
    (128, .bin .add .W64 (.var 109) (.bin .mul .W64 (.bin .add .W64 (.var 120) (.lit 1)) (.lit 8)))]

/-- Past the last name: the length. -/
def σC : List (Nat × Sym) := [(32, .bin .add .W64 (.var 120) (.lit 1))]


/-- `8 (n - j)` less `8`, as `s48` computes it: `8 (n - j - 1)`. -/
theorem s48_left (h : SHyp c) {g : Nat → BitVec 64} {env : Env} (henv : env.vars = g) {j : Nat}
    (hj : j < c.A.names.length)
    (h122 : g 122 = BitVec.ofNat 64 (8 * (c.A.names.length - j))) :
    (Sym.bin .add .W64 (.lit 18446744073709551608) (.var 122)).eval env =
      BitVec.ofNat 64 (8 * (c.A.names.length - (j + 1))) := by
  have hlt : c.A.names.length < 2 ^ 32 := (area_ok h (j := 4) (by decide)).1
  have h35 : 8 * (c.A.names.length - j) < 2 ^ 35 := by omega
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (env.vars 122) = _
  rw [henv, h122, addNeg8 (by omega) (Nat.lt_of_lt_of_le h35 (Nat.pow_le_pow_right (by decide)
    (by decide))), Nat.sub_sub]

/-- The names left past name `j`: none exactly when `j + 1 = n`. -/
theorem s48_last (h : SHyp c) {env : Env} {j : Nat} (hj : j < c.A.names.length) {b : Bool}
    (he : (Sym.bin .add .W64 (.lit 18446744073709551608) (.var 122)).eval env =
      BitVec.ofNat 64 (8 * (c.A.names.length - (j + 1))))
    (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 122)) (.lit 0)).eval
      env = b) : j + 1 = c.A.names.length ↔ b = true := by
  have hlt : c.A.names.length < 2 ^ 32 := (area_ok h (j := 4) (by decide)).1
  have h35 : 8 * (c.A.names.length - (j + 1)) < 2 ^ 35 := by omega
  rw [ev_eqlit0, he] at hc
  rw [← hc, decide_eq_true_iff, ofNat_eq0_iff (Nat.lt_of_lt_of_le h35 (Nat.pow_le_pow_right
    (by decide) (by decide)))]
  omega

/-- Slot `j`'s address, region 6 of `s48`. -/
theorem s48_base {g : Nat → BitVec 64} {s : MachineState} {j : Nat}
    (hA : AtS c s48 (PU8R c j) g s) : g 127 = g 31 + BitVec.ofNat 64 (16 * j) := by
  have hal := hA.m.aliases (.bin .add .W64 (.var 31) (.var 121)) 6 0 (by decide)
  have e6 : (s48.envAt c.k g s.data).regions[6]? = some (g 127, 16) := rfl
  rw [Env.base_eq e6, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
  rw [← hal]
  show BinOp.apply .add .W64 (g 31) (g 121) = _
  rw [hA.p.2.2.1.2.2.2.1]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **`s48`'s writes**: region 6, slot `j` of the buffer, in the block `start` owns. -/
theorem s48_lim {g : Nat → BitVec 64} {s : MachineState} {j : Nat}
    (hA : AtS c s48 (PU8R c j) g s) {a : BitVec 64}
    (ha : InLim (s48.envAt c.k g s.data) [(6, 0, 16)] a) :
    InTodo (vecBlock 16 c.A.names.length (g 31).toNat) a := by
  obtain ⟨hnw, hin⟩ := slot_facts hA.p.1 hA.p.2.1
  have e6 : (s48.envAt c.k g s.data).regions[6]? = some (g 127, 16) := rfl
  have h127 := s48_base hA
  rw [← h127] at hnw hin
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw (inLim_single e6 hnw ha)
  exact hin i hi

/-- **Name `j`'s `&str` stored** by a leaf of `s48`'s walk (its pointer, ghost 131, and its byte
count, 132, at slot `j`, region 6): the buffer's first `16 j` bytes as before, slot `j`'s two
words. -/
theorem s48_store (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState} {j : Nat}
    (hA : AtS c s48 (PU8R c j) g s) {S : SState} {s1 : MachineState}
    (hm : Match (s48.envAt c.k g s.data) S s1.data)
    (hw0 : ∀ i < 8, findWrite 6 (0 + i) S.mem = some (.var 131, i))
    (hw8 : ∀ i < 8, findWrite 6 (8 + i) S.mem = some (.var 132, i))
    (hsame : ∀ a, ¬ InLim (s48.envAt c.k g s.data) (dirty0 ++ [(6, 0, 16)]) a →
      s1.data.dmem.get? a = s.data.dmem.get? a) :
    AgreeAt s.data.dmem s1.data.dmem (g 31) (16 * j) ∧
      BitVec.ofNat 64 (fieldOf s1.data.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 0) =
        BitVec.ofNat 64 (c.aptr 3 + c.off j) ∧
      fieldOf s1.data.dmem (g 31 + BitVec.ofNat 64 (16 * j)) 1 = c.sz j := by
  obtain ⟨hj, hb, -, -, -, -, h131, h132, -⟩ := hA.p
  have hn0 : c.A.names.length ≠ 0 := by omega
  have e6 : (s48.envAt c.k g s.data).regions[6]? = some (g 127, 16) := rfl
  have h127 := s48_base hA
  have hnwB := buf_nw hn0 hb
  unfold NoWrap at hnwB
  have hnw6 : NoWrap (g 127) 16 := by
    unfold NoWrap
    rw [h127, toNat_add_ofNat _ _ (by omega)]
    omega
  have w0 := written_word hm e6 (o := 0) (v := .var 131) (by decide) hw0
  have w8 := written_word hm e6 (o := 8) (v := .var 132) (by decide) hw8
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have hsz : c.sz j < 2 ^ 64 := by
    have := c.off_sz_le hj
    have := tot_lt h
    omega
  refine ⟨fun i hi ↦ hsame _ fun hl ↦ ?_, ?_, ?_⟩
  · rcases inLim_append.mp hl with hl | hl
    · exact (writable_lim h h.got rfl hA.fixed (by decide +kernel) hl).1.not_fresh
        (buf_fresh hn0 hb (by omega))
    · have hr := inLim_single e6 hnw6 hl
      rw [h127, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hr
      omega
  · rw [← h127, w0]
    show BitVec.ofNat 64 (g 131).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, h131]
  · have e1 : fieldOf s1.data.dmem (g 127) 1 = fieldOf s1.data.dmem (g 127 + BitVec.ofNat 64 8) 0 := by
      unfold fieldOf
      rw [Nat.mul_one, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [← h127, e1, w8]
    show (g 132).toNat = _
    rw [h132, toNat_ofNat_lt hsz]

/-- **`s48`'s walk**: name `j`'s `&str` stored at slot `j`; to `l44` at `j + 1`, or past the last
name, every byte used (the other side dead), to `c56`. -/
theorem stepS48 (h : SHyp c) (hp : Placed code c.k) {Q : MachineState → Prop} {j : Nat}
    (kL : ∀ g s, AtS c l44 (PL44 c (j + 1)) g s → Eventually (step1 Host.exe) Q s)
    (kC : ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c s48 (PU8R c j) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  obtain ⟨hj, hb, hN, h129, h133, -, -, -, hg⟩ := hA.p
  obtain ⟨h30, h2, h120, h121, h122, h124, hat, hin⟩ := hN
  have henv : (s48.envAt c.k g s.data).vars = g := rfl
  have hn0 : c.A.names.length ≠ 0 := by omega
  have hleft := s48_left h henv hj h122
  have hsz : c.sz j < 2 ^ 64 := by
    have := c.off_sz_le hj
    have := tot_lt h
    omega
  have hlt : c.A.names.length < 2 ^ 32 := (area_ok h (j := 4) (by decide)).1
  have h120' : BinOp.apply .add .W64 (g 120) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by
    rw [h120]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  refine At2.walk hp hA wS48 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Past the last name, every byte used: to `c56`.
    have hjn : j + 1 = c.A.names.length := (s48_last h hj hleft hc.2.1).mpr rfl
    refine kC _ s1 (edge_heap h rfl hA hb hm hpc (B := c56) (σs := σC) (p := 6) (limF := dirty0)
      (limH := [(6, 0, 16)]) (by decide +kernel) (by decide +kernel) (fun a ha ↦ s48_lim hA ha)
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) fun hb1 hsame ↦ ?_)
    obtain ⟨hag, hf0, hf1⟩ := s48_store h hA hm (by decide +kernel) (by decide +kernel) hsame
    obtain ⟨hat1, hin1⟩ := names_snoc h hj hat hin hag hb.2.2.1 hb1.2.2.1 hf0 hf1
    have ht : c.A.names.take (j + 1) = c.A.names := List.take_of_length_le (by omega)
    rw [ht] at hat1 hin1
    have e30 : (gOf σC (s48.envAt c.k g s.data) 30).toNat = c.A.names.length := h30
    have e32 : (gOf σC (s48.envAt c.k g s.data) 32).toNat = c.A.names.length := by
      show (BinOp.apply .add .W64 (g 120) (BitVec.ofNat 64 1)).toNat = _
      rw [h120', toNat_ofNat_lt (by omega), hjn]
    refine ⟨by rw [e30]; exact hb1, ⟨e32, e30, le_of_eq e30.symm, by rw [e30]; omega, hat1, hin1, names_lt h⟩,
      ga_keep henv (fun j h1 h2 ↦ by interval_cases j <;> rfl) hg⟩
  · -- Past the last name, a byte left: dead.
    exfalso
    have hjn : j + 1 = c.A.names.length := (s48_last h hj hleft hc.2.1).mpr rfl
    have h0 : g 133 = 0#64 := by
      rw [h133, Nat.sub_sub, ← c.off_succ hj, hjn, c.off_len, Nat.sub_self]
    exact absurd ((cnd0 hc.1).mp h0) (by decide)
  · -- On to name `j + 1`.
    have hj1 : j + 1 < c.A.names.length := by
      have := (s48_last h hj hleft hc.1).not.mpr (by decide)
      omega
    have h128 : gOf σN (s48.envAt c.k g s.data) 128 = BitVec.ofNat 64 (c.pNL + 8 * (j + 1)) :=
      nl_addr hn0 hg h120'
    refine kL _ s1 (into_l44 h rfl hA hm hpc (σs := σN) (limH := [(6, 0, 16)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hb (fun a ha ↦ s48_lim hA ha) hj1 h128 rfl
      fun hb1 hsame ↦ ?_)
    obtain ⟨hag, hf0, hf1⟩ := s48_store h hA hm (by decide +kernel) (by decide +kernel) hsame
    have h121' : gOf σN (s48.envAt c.k g s.data) 121 = BitVec.ofNat 64 (16 * (j + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 121) = _
      rw [h121]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, show 16 + 16 * j = 16 * (j + 1) by omega]
    have h124' : gOf σN (s48.envAt c.k g s.data) 124 = BitVec.ofNat 64 (c.aptr 3 + c.off (j + 1)) := by
      show BinOp.apply .add .W64 (g 129) (g 124) = _
      rw [h124, h129]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, c.off_succ hj, Nat.add_comm (c.sz j), Nat.add_assoc]
    have h123' : gOf σN (s48.envAt c.k g s.data) 123 = BitVec.ofNat 64 (c.tot - c.off (j + 1)) := by
      show g 133 = _
      rw [h133, c.off_succ hj, Nat.sub_sub]
    exact ⟨hj1, hb1, NamesJ.snoc h hj ⟨h30, h2, h120, h121, h122, h124, hat, hin⟩ hag hb.2.2.1
      hb1.2.2.1 hf0 hf1 rfl rfl h120' h121' hleft h124', h123',
      ga_keep henv (fun j h1 h2 ↦ by interval_cases j <;> rfl) hg⟩


/-! ## Phase B -/

/-- **The names' loop from name `j`**, `k` names left: each name's walk (`l44`, `u8R`, `s48`), to
`c56` past the last. -/
theorem loopB (h : SHyp c) (hp : Placed code c.k) (hu8 : FromUtf8Spec c.S) (hS : 88 ≤ c.S)
    {Q : MachineState → Prop} (kC : ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ k j, c.A.names.length - j = k → ∀ g s, AtS c l44 (PL44 c j) g s →
      Eventually (step1 Host.exe) Q s := by
  intro k
  induction k with
  | zero => exact fun j hk g s hA ↦ absurd hA.p.1 (by omega)
  | succ k ih =>
    exact fun j hk ↦ stepL44 h hp hu8 hS (stepU8R h hp (stepS48 h hp
      (fun g s hA ↦ ih (j + 1) (by omega) g s hA) kC))

/-- **Phase B**: from `a39`, the names' `Vec` made and filled, to `c56`; its allocation refused,
to `retS` (`ALLOC_FAILED`). -/
theorem phaseB (h : SHyp c) (hp : Placed code c.k)
    (hfg : ProverAsm.Runtime.X64.FinishGrow.FgSpec ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym
      c.rt c.S 16)
    (hu8 : FromUtf8Spec c.S) (hS : 88 ≤ c.S) {Q : MachineState → Prop}
    (kC : ∀ g s, AtS c c56 (PC56 c) g s → Eventually (step1 Host.exe) Q s)
    (kR : ∀ g s, AtS c retS (PRet c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c a39 (PA c 8 8) g s → Eventually (step1 Host.exe) Q s :=
  stepB39 h hp kC (stepFgR h hp (stepX43 h hp (loopB h hp hu8 hS kC _ 0 rfl)) kR) hfg

end

end

#guard_axioms stepS48
#guard_axioms phaseB

end ProverX64V3Clmul.Shim.StartK
