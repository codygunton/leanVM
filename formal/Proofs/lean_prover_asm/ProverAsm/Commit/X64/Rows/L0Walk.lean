module

public import ProverAsm.Commit.X64.Rows.L0Call
public import ProverAsm.Bus.X64.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Elf.X64.Sym.Cfg.Cut2
import ProverAsm.Heavy

/-!
# The L0 call of `rows` in `recursive_prover_with_prepared_basis`: the walk

`l0_enter`: from the return of `group_positions` (3283) the code loads the group's vector and the message's, stores the
group's length as the stack argument, and calls `rows` (3292, its return address 3293).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

/-- **After `group_positions`** (3283). The regions: the stack argument with the return slot; the group's vector at
`336(%rsp)`; the message's length at `560(%rsp)`; its pointer at `664(%rsp)`. The frame between them is not named. -/
def cL0 : Cut2 where
  i := 3283
  rs := [(17, 16), (18, 24), (19, 8), (20, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨2, 0, 8, .var 23⟩, ⟨3, 0, 8, .var 24⟩]
  aliases := [(.ptr 0 352, 1, 8), (.ptr 0 360, 1, 16), (.ptr 0 568, 2, 0), (.ptr 0 672, 3, 0)]
  ret := 3293

/-- The ghosts: the regions' bases, the group's buffer and length, the message's length and pointer. -/
def gL0 (m : MachineData) (gp : BitVec 64) (n len : Nat) (mp : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m - 8#64
  | 18 => frameAt m 336
  | 19 => frameAt m 560
  | 20 => frameAt m 664
  | 21 => gp
  | 22 => BitVec.ofNat 64 n
  | 23 => BitVec.ofNat 64 len
  | 24 => mp
  | _ => 0

sym_walk wL0 := run code [] [3293] cL0.i cL0.S

theorem wL0_ok : writesWithin wL0.S0 [(0, 0, 16)] = true ∧ wL0.S0.reg .rsp = some (.ptr 0 0) ∧
    wL0.S0.reg .rdi = some (.ptr 0 264) ∧ wL0.S0.reg .rsi = some (.ptr 0 1584) ∧ wL0.S0.reg .rdx = some (.ptr 0 1512) ∧
    wL0.S0.reg .rcx = some (.var 24) ∧ wL0.S0.reg .r8 = some (.var 23) ∧ wL0.S0.reg .r9 = some (.var 21) := by
  decide +kernel

end

public section

theorem fr_add (m : MachineData) (a b : Nat) : frameAt m a + BitVec.ofNat 64 b = frameAt m (a + b) := by
  unfold frameAt off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- One address of the frame in two forms. -/
theorem fr_eq (m : MachineData) {a b c d : Nat} (h : a + b = c + d) :
    frameAt m a + BitVec.ofNat 64 b = frameAt m c + BitVec.ofNat 64 d := by
  rw [fr_add, fr_add, h]

section
variable [Host] {k S n len : Nat} {m : MachineData} {gp mp : BitVec 64}

/-- **From the return of `group_positions` to the entry of `rows`**, with the registers and the stack argument. -/
theorem l0_enter (hp : NativeRustcX64.Placed code k) (hS : StackOk m (S + 8)) (hnw : NoWrap (rspOf m) 7768)
    (h1 : UsizeAt m.dmem (frameAt m 344) gp.toNat) (h2 : UsizeAt m.dmem (frameAt m 352) n)
    (h3 : UsizeAt m.dmem (frameAt m 560) len) (h4 : UsizeAt m.dmem (frameAt m 664) mp.toNat)
    (h0 : ∃ v, UsizeAt m.dmem (frameAt m 336) v) :
    Eventually (step1 Host.exe) (fun st => st.pc = Kraken.label! rowsLabel ∧ retOf st.data = Host.addrOf (k + 3293) ∧
      CallIn m st.data ∧ reg st.data .rdi = frameAt m 256 ∧ reg st.data .rsi = frameAt m 1576 ∧
      reg st.data .rdx = frameAt m 1504 ∧ reg st.data .rcx = mp ∧ reg st.data .r8 = BitVec.ofNat 64 len ∧
      reg st.data .r9 = gp ∧ UsizeAt st.data.dmem (off (rspOf st.data) 8) n) ⟨m, Host.addrOf (k + 3283)⟩ := by
  have hS1 := hS.1
  have hS2 := hS.2.1
  have hnw' : (rspOf m).toNat + 7768 ≤ 2 ^ 64 := hnw
  obtain ⟨v, hv⟩ := h0
  have e0 : (rspOf m - 8#64).toNat = (rspOf m).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have e : ∀ o < 7768, (frameAt m o).toNat = (rspOf m).toNat + o := fun o ho => toNat_add_ofNat _ _ (by omega)
  have e1 := e 336 (by decide)
  have e2 := e 560 (by decide)
  have e3 := e 664 (by decide)
  obtain ⟨g, hg⟩ : ∃ g, g = gL0 m gp n len mp := ⟨_, rfl⟩
  have hreg : (cL0.envAt k g m).regions = [(rspOf m - 8#64, 16), (frameAt m 336, 24), (frameAt m 560, 8), (frameAt m 664, 8)] := by
    rw [hg]
    rfl
  have key : ∀ (r : Nat) (b : BitVec 64) (sz : Nat), (cL0.envAt k g m).regions[r]? = some (b, sz) →
      (r = 0 ∧ b = rspOf m - 8#64 ∧ sz = 16) ∨ (r = 1 ∧ b = frameAt m 336 ∧ sz = 24) ∨
        (r = 2 ∧ b = frameAt m 560 ∧ sz = 8) ∨ (r = 3 ∧ b = frameAt m 664 ∧ sz = 8) := by
    intro r b sz h
    rw [hreg] at h
    rcases r with _ | _ | _ | _ | r
    all_goals simp at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals simp
  have map : ∀ {o x}, UsizeAt m.dmem (frameAt m o) x → Mapped m.dmem (frameAt m o) 8 := fun h =>
    (ProverAsm.Bus.X64.wordAt_of_usizeAt h).1
  have hwf : (cL0.envAt k g m).WFRo := by
    refine ⟨fun r b sz h => ?_, fun r b sz h i hi => ?_, fun r r' b b' sz sz' _ hne h h' => ?_⟩
    · rcases key r b sz h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> omega
    · show (m.dmem.get? _).isSome
      rcases key r b sz h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · have := hS.2.2 (S + i) (by omega)
        rwa [show rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S + i) = rspOf m - 8#64 + BitVec.ofNat 64 i by
          rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega] at this
      · rcases Nat.lt_or_ge i 8 with h8 | h8
        · exact map hv i h8
        · rcases Nat.lt_or_ge i 16 with h16 | h16
          · have := map h1 (i - 8) (by omega)
            rwa [show frameAt m 344 + BitVec.ofNat 64 (i - 8) = frameAt m 336 + BitVec.ofNat 64 i from
              fr_eq m (by omega)] at this
          · have := map h2 (i - 16) (by omega)
            rwa [show frameAt m 352 + BitVec.ofNat 64 (i - 16) = frameAt m 336 + BitVec.ofNat 64 i from
              fr_eq m (by omega)] at this
      · exact map h3 i hi
      · exact map h4 i hi
    · rcases key r b sz h with ⟨h5, rfl, rfl⟩ | ⟨h5, rfl, rfl⟩ | ⟨h5, rfl, rfl⟩ | ⟨h5, rfl, rfl⟩ <;>
        rcases key r' b' sz' h' with ⟨h6, rfl, rfl⟩ | ⟨h6, rfl, rfl⟩ | ⟨h6, rfl, rfl⟩ | ⟨h6, rfl, rfl⟩ <;> omega
  have b0 : (cL0.envAt k g m).base 0 = rspOf m - 8#64 := Env.base_eq (n := 16) (by rw [hreg]; rfl)
  have b1 : (cL0.envAt k g m).base 1 = frameAt m 336 := Env.base_eq (n := 24) (by rw [hreg]; rfl)
  have b2 : (cL0.envAt k g m).base 2 = frameAt m 560 := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  have b3 : (cL0.envAt k g m).base 3 = frameAt m 664 := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  have pt : ∀ o, (rspOf m - 8#64) + BitVec.ofInt 64 ((8 + o : Nat) : Int) = frameAt m o := fun o => by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_add]
    show _ = rspOf m + _
    bv_omega
  have hmt : Match (cL0.envAt k g m) cL0.S m := by
    refine Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => by cases hq) (fun q hq => ?_)
      (fun q hq => by cases hq) (fun q hq => by cases hq)
    · obtain rfl := List.mem_singleton.mp hq
      show rspOf m = (cL0.envAt k g m).base 0 + BitVec.ofInt 64 8
      rw [b0]
      exact (BitVec.sub_add_cancel _ _).symm
    · simp only [cL0, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · show m.dmem.get? ((cL0.envAt k g m).base 1 + BitVec.ofNat 64 (8 + i)) = some (byteOf (g 21) i)
        rw [b1, hg]
        have := ProverAsm.Bus.X64.bytes_of_usizeAt h1 i hi
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show frameAt m 344 + BitVec.ofNat 64 i = frameAt m 336 + BitVec.ofNat 64 (8 + i) from
              fr_eq m (by omega)] at this
      · show m.dmem.get? ((cL0.envAt k g m).base 1 + BitVec.ofNat 64 (16 + i)) = some (byteOf (g 22) i)
        rw [b1, hg]
        have := ProverAsm.Bus.X64.bytes_of_usizeAt h2 i hi
        rwa [show frameAt m 352 + BitVec.ofNat 64 i = frameAt m 336 + BitVec.ofNat 64 (16 + i) from
              fr_eq m (by omega)] at this
      · show m.dmem.get? ((cL0.envAt k g m).base 2 + BitVec.ofNat 64 (0 + i)) = some (byteOf (g 23) i)
        rw [b2, hg, Nat.zero_add]
        exact ProverAsm.Bus.X64.bytes_of_usizeAt h3 i hi
      · show m.dmem.get? ((cL0.envAt k g m).base 3 + BitVec.ofNat 64 (0 + i)) = some (byteOf (g 24) i)
        rw [b3, hg, Nat.zero_add]
        have := ProverAsm.Bus.X64.bytes_of_usizeAt h4 i hi
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · simp only [cL0, List.mem_cons, List.not_mem_nil, or_false] at hq
      have a1 : frameAt m 344 = frameAt m 336 + BitVec.ofInt 64 8 := (fr_add m 336 8).symm
      have a2 : frameAt m 352 = frameAt m 336 + BitVec.ofInt 64 16 := (fr_add m 336 16).symm
      rcases hq with rfl | rfl | rfl | rfl
      · show (cL0.envAt k g m).base 0 + BitVec.ofInt 64 352 = (cL0.envAt k g m).base 1 + BitVec.ofInt 64 8
        rw [b0, b1, ← a1]
        exact pt 344
      · show (cL0.envAt k g m).base 0 + BitVec.ofInt 64 360 = (cL0.envAt k g m).base 1 + BitVec.ofInt 64 16
        rw [b0, b1, ← a2]
        exact pt 352
      · show (cL0.envAt k g m).base 0 + BitVec.ofInt 64 568 = (cL0.envAt k g m).base 2 + BitVec.ofInt 64 0
        rw [b0, b2]
        exact (pt 560).trans (BitVec.add_zero _).symm
      · show (cL0.envAt k g m).base 0 + BitVec.ofInt 64 672 = (cL0.envAt k g m).base 3 + BitVec.ofInt 64 0
        rw [b0, b3]
        exact (pt 664).trans (BitVec.add_zero _).symm
  refine walk_then hp wL0 hwf ⟨rfl, trivial⟩ rfl hmt ⟨fun st ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := wL0_ok
  have p0 : ∀ r o, wL0.S0.reg r = some (.ptr 0 ((8 + o : Nat) : Int)) → reg st.data r = frameAt m o := fun r o h => by
    refine (hm.regs _ _ h).trans ?_
    show (cL0.envAt k g m).base 0 + _ = _
    rw [b0]
    exact pt o
  have hrsp : rspOf st.data = rspOf m - 8#64 := by
    refine (hm.regs _ _ l2).trans ?_
    show (cL0.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [b0]
    exact BitVec.add_zero _
  have hso : SameOutside m.dmem st.data.dmem (InRange (rspOf m - 8#64) 16) :=
    (hm.sameOutside_within hwf l1).mono fun a ⟨q, hq, b, sz, hb, h5, h6⟩ => by
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg] at hb
      simp at hb
      obtain ⟨rfl, -⟩ := hb
      simp only at h5 h6
      rw [inRange_iff (by omega)]
      omega
  refine ⟨hpc.1, hpc.2, ⟨hrsp, hm.df, hm.kept_ro hwf, hso⟩, p0 _ 256 l3, p0 _ 1576 l4,
    p0 _ 1504 l5, (hm.regs _ _ l6).trans (by rw [hg]; rfl), (hm.regs _ _ l7).trans (by rw [hg]; rfl),
    (hm.regs _ _ l8).trans (by rw [hg]; rfl), ?_⟩
  have h6 : n = (BitVec.ofNat 64 n).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2.1]
  rw [h6]
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => ?_
  have h5 := ProverAsm.Bus.X64.word_at hm (r := 0) (off := 8) (v := .var 22) (by rw [hreg]; rfl) (by decide)
    (by decide +kernel) i hi
  rw [hrsp]
  refine h5.trans ?_
  rw [show (Sym.var 22).eval (cL0.envAt k g m) = g 22 from rfl, hg]
  rfl

end

end

#guard_axioms l0_enter

end ProverAsm.Commit.X64.Rows
