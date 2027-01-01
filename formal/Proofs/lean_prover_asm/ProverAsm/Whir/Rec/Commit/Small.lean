module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Field.PrimitivesLog2StrictUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnteredSpanDrop
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Field.PrimitivesLog2StrictUsize
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.EnteredSpanDrop

/-!
# Two small functions that the commitment calls (x86-64)

- `log2_spec`: `log2_strict_usize` of a power of two is its exponent.
- `span_spec`: the drop of a `tracing` span that no subscriber entered (its first word is `2`) does nothing.

Each writes only its own frame (`Quiet`).
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit

set_option Elab.async false

@[expose] public section

/-- The symbol of `log2_strict_usize`. -/
abbrev log2L : Label := "_RNvCs7VU6Pm764Vb_21primitives_x86v3clmul17log2_strict_usize"

/-- The symbol of the drop of a `tracing` span. -/
abbrev spanL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCse17wdnk3MrT_7tracing4span11EnteredSpanECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

abbrev log2Code : List Directive := ProverX64V3Clmul.Field.PrimitivesLog2StrictUsize.code

abbrev spanCode : List Directive := ProverX64V3Clmul.Runtime.EnteredSpanDrop.code

/-- **A call that only used `S` bytes of its stack**: it came back, and the rest is as before. -/
structure Quiet (S : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  df : st.data.df = m.df
  saved : Saved m st.data
  kept : Kept m.dmem st.data.dmem
  same : SameOutside m.dmem st.data.dmem (scratch m S)

/-- The entry of `log2_strict_usize`. -/
def atLog : Cut2 := Cut2.entry 24 [] [] []

/-- The entry of the drop of a span, its first word `2`. Region `1`: that word. -/
def atSpan : Cut2 := Cut2.entry 40 [(5, 8)] [] [⟨1, 0, 8, .lit 2⟩]

sym_walk wLog := run log2Code [(5, 9)] [9] atLog.i atLog.S
sym_walk wSpan := run spanCode [(8, 47)] [9] atSpan.i atSpan.S

end

public section

variable {k : Nat} {m : MachineData}

/-- The stack below RSP with the return address. -/
theorem frame_region {n : Nat} (hs : StackOk m n) {r : BitVec 64 × Nat} (hr : r ∈ [(rspOf m - BitVec.ofNat 64 n, n + 8)]) : Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨hs.2.2, ?_⟩
  have h1 := hs.1
  have h2 := hs.2.1
  unfold NoWrap
  simp only
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem quiet_of {n : Nat} (hs : StackOk m n) {st : MachineState} {lim : List (Nat × Nat × Nat)} {env : Env} (h0 : env.regions[0]? = some (rspOf m - BitVec.ofNat 64 n, n + 8))
    (hl : ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 ≤ n) (h1 : st.pc = retOf m) (h2 : rspOf st.data = rspOf m + 8#64) (h3 : Saved m st.data) (h4 : st.data.df = m.df)
    (h6 : SameOutside m.dmem st.data.dmem fun q ↦ InLim env lim q) : Quiet n m st := by
  refine ⟨h1, h2, h4, h3, h3.2, h6.mono fun q ⟨p, hp, b, sz, hb, a1, a2⟩ ↦ ?_⟩
  obtain ⟨hp0, hp2⟩ := hl p hp
  rw [hp0, h0] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hw := (frame_region hs (List.mem_singleton_self _)).2
  unfold scratch
  unfold NoWrap at hw
  simp only at hw a1 a2
  rw [inRange_iff (by omega)]
  omega

theorem one_bit : ∀ j < 64, UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ j)) = 1#64 ∧ UnOp.apply .ctz .W64 (BitVec.ofNat 64 (2 ^ j)) = BitVec.ofNat 64 j := by decide +kernel

/-- **`log2_strict_usize` of `2 ^ j` is `j`.** -/
theorem log2_spec [Host] (hp : Placed log2Code k) (hs : StackOk m 24) {j : Nat} (hj : j < 64) (h : (reg m .rdi).toNat = 2 ^ j) :
    Eventually (step1 Host.exe) (fun st ↦ Quiet 24 m st ∧ (reg st.data .rax).toNat = j) ⟨m, Kraken.label! log2L⟩ := by
  rw [show Kraken.label! log2L = Host.addrOf k from hp.label (j := 0) rfl]
  have hr : (atLog.envAt k (entryG m 24 []) m).regions = [(rspOf m - BitVec.ofNat 64 24, 32)] := rfl
  have hA : At2 k m 24 (fun _ ↦ False) (fun _ _ ↦ False) atLog (fun _ _ ↦ True) (entryG m 24 []) ⟨m, Host.addrOf k⟩ :=
    At2.entry2 (wf_of (fun r hr' ↦ frame_region hs (hr ▸ hr')) (by show List.Pairwise _ [_]; exact List.pairwise_singleton _ _)) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ _ _ _ _ _ h ↦ h) trivial
  have hx : reg m .rdi = BitVec.ofNat 64 (2 ^ j) := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)])
  have hc : (atLog.envAt k (entryG m 24 []) m).vars 5 = BitVec.ofNat 64 (2 ^ j) := hx
  refine At2.walk hp hA wLog ⟨trivial, trivial, trivial⟩ ⟨fun st ⟨_, hc', _⟩ ↦ ?_, fun st ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h1 : (!CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 ((atLog.envAt k (entryG m 24 []) m).vars 5)) (BitVec.ofNat 64 1)) = true := hc'.1
    rw [hc, (one_bit j hj).1] at h1
    exact absurd h1 (by decide)
  · have he := hA.exit hm hpc (lim := [(0, 0, 24)]) (by decide +kernel)
    obtain ⟨h1, h2, h3, -⟩ := he
    refine .done _ ⟨quiet_of hs (lim := [(0, 0, 24)]) (env := atLog.envAt k (entryG m 24 []) m) rfl (by simp) h1 h2 h3 hm.df (hm.sameOutside_within hA.wf (by decide +kernel)), ?_⟩
    have h5 : reg st.data .rax = UnOp.apply .ctz .W64 ((atLog.envAt k (entryG m 24 []) m).vars 5) := hm.regs .rax _ rfl
    rw [h5, hc, (one_bit j hj).2, BitVec.toNat_ofNat]
    omega

/-- **The drop of a `tracing` span that is none.** -/
theorem span_spec [Host] (hp : Placed spanCode k) (hs : StackOk m 40) (hw : WordAt m.dmem (reg m .rdi) 8 2) (hn : NoWrap (reg m .rdi) 8)
    (ha : Apart (reg m .rdi) 8 (rspOf m - BitVec.ofNat 64 40) 48) : Eventually (step1 Host.exe) (Quiet 40 m) ⟨m, Kraken.label! spanL⟩ := by
  rw [show Kraken.label! spanL = Host.addrOf k from hp.label (j := 0) rfl]
  have hA : At2 k m 40 (fun _ ↦ False) (fun _ _ ↦ False) atSpan (fun _ _ ↦ True) (entryG m 40 []) ⟨m, Host.addrOf k⟩ := by
    refine At2.entry2 (wf_of (fun r hr' ↦ ?_) ?_) (fun w hw' i hi ↦ ?_) (fun _ _ _ _ _ _ h ↦ h) trivial
    · have hr' : r ∈ [(rspOf m - BitVec.ofNat 64 40, 48), (reg m .rdi, 8)] := hr'
      rcases List.mem_cons.mp hr' with h | h
      · exact frame_region hs (List.mem_singleton.mpr h)
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hw.1, hn⟩
    · show List.Pairwise _ [_, _]
      exact List.pairwise_pair.mpr (Or.symm ha)
    · obtain rfl := List.mem_singleton.mp hw'
      have h := known_word (d := m) (v := 2#64) hw hi
      show m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf 2#64 i)
      rw [Nat.zero_add]
      exact h
  refine At2.walk hp hA wSpan ⟨trivial, trivial⟩ ⟨fun st ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc (lim := [(0, 0, 40)]) (by decide +kernel)
  exact .done _ (quiet_of hs (lim := [(0, 0, 40)]) (env := atSpan.envAt k (entryG m 40 []) m) rfl (by simp) h1 h2 h3 hm.df (hm.sameOutside_within hA.wf (by decide +kernel)))

end

end ProverAsm.Whir.Rec.Commit
