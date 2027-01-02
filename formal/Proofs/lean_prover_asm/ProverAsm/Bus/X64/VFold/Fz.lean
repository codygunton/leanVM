module

public import ProverAsm.Bus.X64.VFold.G3Rows
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.G3Rows
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: the fold's setup

From `fo` (both input groups staged, at 5632 and 7168) the code loads the challenge (region 11,
ghosts 60 to 83 at `fz`), keeps its coefficients and their pairs' XORs on the stack (`chalW`), and
zeros the folded group's 1536 bytes at 1664 (`memset`): `fo_step`, to `fz`. `fz` keeps the staged
groups in memory, not as ghosts (`Pfz`), so its edge checks no group word.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wFo := run code jumpTargets cuts fo.i fo.S

/-- The edge from `fo` to `fz`: the challenge's 24 words (region 11), ghosts 60 to 83. -/
def σFz : List (Nat × Sym) := (List.range' 60 24).map fun y => (y, .load 11 (8 * (y - 60)) 8)

/-- A walk writes none of the 1536 bytes at `o` of the local area. -/
def noW (o : Nat) (Sy : SState) : Bool :=
  (List.range 1536).all fun j => findWrite 8 (o + j) Sy.mem == none

theorem noW_get {o : Nat} {Sy : SState} (h : noW o Sy = true) {j : Nat} (hj : j < 1536) :
    findWrite 8 (o + j) Sy.mem = none := by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact beq_iff_eq.mp this

/-- A staged group's word is a cut's word. -/
theorem sgW_mem {o b q : Nat} (hq : q < 192) {ws : List Write} (h : sgW o b ⊆ ws) :
    (⟨8, o + 8 * q, 8, .var (b + q)⟩ : Write) ∈ ws :=
  h (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)

theorem fo_ok : callOk2 σFz [] [] fo fz 15 wFo.S0 dirtyC [(8, 1664, 1664 + 1536)] [] = true ∧
    (fo.dirty ++ dirtyB ++ [(8, 1664, 1664 + 1536)]).all (covered σFz (exOf [] []) fo fz) = true ∧
    noW 5632 wFo.S0 = true ∧ noW 7168 wFo.S0 = true :=
  ⟨callOk2_of_callOkF (k0 := 60) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem fo_regs : wFo.S0.reg .rdi = some (.ptr 8 1664) ∧ wFo.S0.reg .rsi = some (.lit 0) ∧
    wFo.S0.reg .rdx = some (.lit 1536) ∧ wFo.S0.reg .rsp = some (.ptr 8 (-8)) := by
  decide +kernel

theorem σFz_lookup {q : Nat} (hq : q < 24) : σFz.lookup (60 + q) = some (.load 11 (8 * q) 8) := by
  unfold σFz
  rw [lookup_range' 24 60 (60 + q) (by omega) (by omega), Nat.add_sub_cancel_left]

theorem σFz_none {j : Nat} (hj : j < 60) : σFz.lookup j = none := by
  unfold σFz
  exact lookup_range'_lt 24 60 j hj

/-- A staged group's words in memory, at the local area `l`'s `o`: block `v`'s word `(k, j)` at
`o + 8 (12 v + 4 k + j)`, its bytes `w v k j`'s. -/
def StagedAt (d : DataMem) (l : BitVec 64) (o : Nat) (w : Fin 16 → Fin 3 → Fin 4 → BitVec 64) : Prop :=
  ∀ (v : Fin 16) (k : Fin 3) (j : Fin 4), ∀ t < 8,
    d.get? (l + BitVec.ofNat 64 (o + 8 * (12 * v.val + 4 * k.val + j.val)) + BitVec.ofNat 64 t) =
      some (Sym.byteOf (w v k j) t)

/-- After the challenge's setup and `memset` (`fz`): `Ph`, the challenge's words (ghosts 60 to 83),
input groups `2 g` and `2 g + 1` staged in memory at 5632 and 7168, zeros at 1664. -/
structure Pfz [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  ch : ∀ q < 24, g (60 + q) = word m0.dmem (envW m0 5 + BitVec.ofNat 64 (8 * q))
  st1 : ∃ w, StagedAt d.dmem (g 23) 5632 w ∧ groupOf w = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat)
  st2 : ∃ w, StagedAt d.dmem (g 23) 7168 w ∧
    groupOf w = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1)
  zero : ∀ j < 1536, d.dmem.get? (g 23 + BitVec.ofNat 64 (1664 + j)) = some 0

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The fold's setup** (`fo`): the challenge's words kept, the folded group's bytes zeroed
(`memset`), at `fz`. -/
theorem fo_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hset : MemsetW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) fo (fun g d => Pfo S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X fz Pfz st) st := by
  have hP := hA.p.1
  obtain ⟨-, -, h21, -, -, h30, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) (c := fo) rfl g st.data
  obtain ⟨rdi, rsi, rdx, rsp⟩ := fo_regs
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  have hsf := stack_facts hpre
  obtain ⟨-, hxm, hxw⟩ := env_objs hpre (j := 5) (by decide)
  have e5 : envSz[5]! = 192 := rfl
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wFo ⟨rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := fo.envAt k g st.data
  have hw : writesWithin wFo.S0 dirtyC = true := by
    have h := fo_ok.1
    simp only [callOk2, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  refine Eventually.monoR (zero_call hpre hS hset hSm (A := fo) (B := fz)
    (P' := fun G d => Pfz S inputs dst i m0 G d ∧ X G d) rfl rfl hA hP.toBase hm hpc
    (o := 1664) (n := 1536) (N := 1536) (by decide) le_rfl
    (by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi]
        show env.base 8 + BitVec.ofInt 64 1664 = _
        rw [Env.base_eq h8]; rfl)
    (by rw [show reg st'.data .rdx = _ from hm.regs .rdx _ rdx]; rfl)
    (by rw [show rspOf st'.data = _ from hm.regs .rsp _ rsp,
          alias_ret (k := k) (c := fo) rfl hP.ret st.data, Env.base_eq h9, hP.ret,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (by rw [show reg st'.data .rsi = _ from hm.regs .rsi _ rsi]; rfl)
    (σ := σFz) (res := []) (resM := []) (p := 15) nil_W fo_ok.1 fo_ok.2.1
    fun st2 hM2 hdf2 hz hout => ?_) fun st2 h => ⟨_, h⟩
  have hlow : ∀ j < 60, gC σFz [] [] env st2.data j = g j := fun j hj => sv_keep (σFz_none hj)
  have hPh := hP.toPh.keep hM2 hdf2 (fun j hj => hlow j (by omega)) (sv_keep rfl)
  obtain ⟨hfr, hal, hbd⟩ := loop_post hpre (B := fz) rfl rfl rfl hPh (by rw [hlow 21 (by decide)]; exact h21)
    (by rw [hlow 30 (by decide)]; exact h30)
  -- the staged groups' words, kept by the walk and `memset`
  have hsg : ∀ o b : Nat, noW o wFo.S0 = true → sgW o b ⊆ fo.words → 3200 ≤ o → o + 1536 ≤ 8768 →
      ∀ q < 192, ∀ t < 8, st2.data.dmem.get? (g 23 + BitVec.ofNat 64 (o + 8 * q) + BitVec.ofNat 64 t) =
        some (Sym.byteOf (g (b + q)) t) :=
    fun o b hs hws ho ho' q hq t ht => by
      have e : (g 23 + BitVec.ofNat 64 (o + 8 * q) + BitVec.ofNat 64 t).toNat = (g 23).toNat + (o + (8 * q + t)) := by
        rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega
      rw [hout _ (fun h => by have := h.2; rw [e] at this; omega), addr_add, show o + 8 * q + t = o + (8 * q + t) by omega,
        hm.mem 8 (g 23) 8768 h8 _ (by omega)]
      unfold memByte
      rw [noW_get hs (by omega), ← Env.base_eq h8, show o + (8 * q + t) = (o + 8 * q) + t by omega]
      exact hA.m.known _ (sgW_mem hq hws) t ht
  refine ⟨hfr, hal, hbd, ?_, hX _ _ _ _ hA.p.2 (hlow 31 (by decide)) (hlow 33 (by decide))
    (fun j hj => sv_keep (keepsM_none (by decide) j hj))
    (stk_call hpre hS rfl hA hP.toBase hm hw (o := 1664) (n := 1536) (by decide) hout)⟩
  refine
    { toPh := hPh,
      ch := fun q hq => ?_,
      st1 := ?_,
      st2 := ?_,
      zero := fun j hj => (hlow 23 (by decide)).symm ▸ hz j hj }
  · -- the challenge's words
    show (sv σFz (60 + q)).eval env = _
    rw [sv, σFz_lookup hq, Option.getD_some]
    have hb : env.base 11 = envW m0 5 := by
      rw [Env.base_eq (show env.regions[11]? = some (g 26, 192) from rfl), hP.chal]
    refine (word_of_bytes fun t ht => ?_).symm
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hxm (8 * q + t) (by omega))
    show _ = some (Sym.byteOf (env.load 11 (8 * q) 8) t)
    rw [byteOf_load ht le_rfl, hb, addr_add, show env.mem0 = st.data.dmem from rfl,
      byte_now hpre (by omega) hP.mem (hxw _ (by omega)), hy, Option.getD_some]
  · rw [show gC σFz [] [] env st2.data 23 = g 23 from hlow 23 (by decide),
      show gC σFz [] [] env st2.data 31 = g 31 from hlow 31 (by decide), ← hP.st1]
    exact ⟨_, fun v kk jj => hsg 5632 400 fo_ok.2.2.1 (fun w hw => by simp [fo, mk, hw]) (by decide) (by decide) _
      (by omega), rfl⟩
  · rw [show gC σFz [] [] env st2.data 23 = g 23 from hlow 23 (by decide),
      show gC σFz [] [] env st2.data 31 = g 31 from hlow 31 (by decide), ← hP.st2]
    exact ⟨_, fun v kk jj => hsg 7168 600 fo_ok.2.2.2 (fun w hw => by simp [fo, mk, hw]) (by decide) (by decide) _
      (by omega), rfl⟩

end

end

end ProverAsm.Bus.X64.VFold
