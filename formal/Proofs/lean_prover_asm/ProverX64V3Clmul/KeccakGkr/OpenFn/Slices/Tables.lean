module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.FoldCall
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Model
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextHead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import Elf.X64.Sym.Div
import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Spec
import ProverAsm.Heavy

/-!
# `open`, the slices: the tables of the steps' point (x86-64)

Directives `1883` to `1968`. The code takes the number of slots from the depth, makes the equality tables of the point's low `8` coordinates and of the others, and the `BitFold` of the low table, which it then frees.

- `StepsKept`: what the two cuts `StepsCut` and `SlicesCut` share besides the run; `StepsKept.keep`: across what writes none of it;
- `TabsKept`: the same with the two tables and the headers in the frame;
- `AtL.divb`: a division of bytes;
- `StepsCut.tables`: from the cut to directive `1968`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.BitFold (newLabel newStack)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-! ## The states -/

/-- The blocks that the run holds from the one cut to the other. -/
def OCall.baseB (c : OCall) (inP ptP : BitVec 64) : List Region := (inP, 98304) :: (ptP, 24 * c.nv) :: c.tabs

/-- **What the cuts `StepsCut` and `SlicesCut` share** besides the run. -/
structure StepsKept (c : OCall) (inP ptP : BitVec 64) (x : StepState) (m : MachineData) : Prop where
  wordsA : WordsA c inP m
  wordsC : WordsC c m
  cwLen : FW c m 392 4096
  bwLen : FW c m 648 4096
  inLen : FW c m 672 4096
  gamma : EsAt m.dmem (c.of 736) [x.gamma]
  point : StepPt c ptP x.rs m
  onInputs : SplitW c m 64 168 ((x.rows 1).getD 0 0)
  onInstance : SplitW c m 240 568 ((x.rows 1).getD 1 0)
  inputs : EsAt m.dmem inP c.inputsT.toList

/-- The offsets of its words. -/
def skOff : List Nat := [360, 792, 656, 664, 784, 40, 136, 128, 488, 392, 648, 672, 368, 80, 120, 64, 72, 168, 240, 248, 568]

/-- The blocks besides the slots while the dispatch runs: the high table, the `BitFold`'s nibble and byte tables. -/
structure TabPtrs where
  hiP : BitVec 64
  nbP : BitVec 64
  tbP : BitVec 64

def TabPtrs.blocks (Q : TabPtrs) (c : OCall) : List Region := [(Q.hiP, 24 * 2 ^ (c.nv - 8)), (Q.nbP, 49152), (Q.tbP, 198912)]

/-- **The tables of the steps' point**: the number of steps and of slots, the `BitFold` of the low `8` coordinates with its nibble table, the equality table of the others. -/
structure TabsKept (c : OCall) (Q : TabPtrs) (rs : List E) (m : MachineData) : Prop where
  n : FW c m 800 c.n
  slots : FW c m 808 64
  fold : FW c m 176 32 ∧ FW c m 184 Q.tbP.toNat ∧ FW c m 192 32 ∧ FW c m 200 768 ∧ FW c m 208 Q.nbP.toNat ∧ FW c m 216 768 ∧ FW c m 224 32
  high : FW c m 400 (2 ^ (c.nv - 8)) ∧ FW c m 408 Q.hiP.toNat ∧ FW c m 416 (2 ^ (c.nv - 8))
  nibs : ∀ e < 768, ∀ h < 2, ∀ i < 32, m.dmem.get? (Q.nbP + BitVec.ofNat 64 (64 * e + 32 * h + i)) = some ((ProverAsm.Mle.bitFoldNew (eqTable (rs.take 8))).nibbles e h i)
  highAt : EsF m.dmem Q.hiP (2 ^ (c.nv - 8)) fun i ↦ (eqTable (rs.drop 8)).getD i 0

/-- **After the first `eq_table`** (directive 1943): the low table is at `loP`. -/
structure LowAt (c : OCall) (inP ptP : BitVec 64) (x : StepState) (loP : BitVec 64) (m : MachineData) : Prop where
  kept : StepsKept c inP ptP x m
  r13 : reg m .r13 = 6#64
  n : FW c m 800 c.n
  slots : FW c m 808 64
  vec : FW c m 88 256 ∧ FW c m 96 loP.toNat ∧ FW c m 104 256
  tab : EsF m.dmem loP 256 (ProverAsm.Mle.eqWeight (x.rs.take 8))

/-- **After `BitFold::new`** (directive 1949): its tables are at `tbP` and `nbP`, its object in the frame. -/
structure FoldAt (c : OCall) (inP ptP : BitVec 64) (x : StepState) (loP nbP tbP : BitVec 64) (m : MachineData) : Prop where
  low : LowAt c inP ptP x loP m
  rbx : reg m .rbx = loP
  r15 : reg m .r15 = c.l + BitVec.ofNat 64 272
  obj : FWs c m.dmem [(272, 32), (280, tbP), (288, 32), (296, 768), (304, nbP), (312, 768), (320, 32)]
  nibs : ∀ e < 768, ∀ h < 2, ∀ i < 32, m.dmem.get? (nbP + BitVec.ofNat 64 (64 * e + 32 * h + i)) = some ((ProverAsm.Mle.bitFoldNew (eqTable (x.rs.take 8))).nibbles e h i)

def tkOff : List Nat := [800, 808, 176, 184, 192, 200, 208, 216, 224, 400, 408, 416]

/-- **The contracts that the stretch takes**: the C library's, and those of the functions that it calls, with stacks that fit. -/
structure SliceLib [Host] (c : OCall) (S Sq Sf : Nat) : Prop where
  lib : Lib c S
  eq : EqTableAbort c.rt Sq c.X
  eqS : 160 ≤ Sq
  eqF : Fits c (frameSize + stackFor (c.nv - 8) Sq)
  eqF8 : Fits c (frameSize + stackFor 8 Sq)
  fold : BitFoldAbort c.rt Sf
  foldF : Fits c (newStack Sf)

/-! ## The walks -/

def taA : SState := withB [frAl] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 624, 8, .lit 12⟩]))
def taAx : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rax) (.lit 24))
def toTaA : To where
  stop := .at 1923
  regs := [(.rax, taAx), (.rcx, .lit 12)]
  fr := [(512, 520), (544, 552)]
def taB : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] []))
def toTaB : To where
  stop := .at 1925
  regs := [(.rax, .un (.zext .W8) .W32 (.reg .rax))]
def taC : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 2)] []))
def toTaC : To where
  stop := .at 1928
  regs := [(.rax, .lit 49)]
def taD : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [fwV 560 0]))
def taLg : Sym := .bin .sub .W64 (.lit 64) (.un .clz .W64 (.reg .rax))
def toTaD : To where
  stop := .at 1937
  regs := [(.r13, taLg)]
  words := [(0, 816, .var 0), (0, 824, .bin .shl .W64 (.lit 1) taLg)]
  fr := [(816, 832)]
def taE : SState := vS [] [] [(.rsp, .ptr 0 16)] [fwV 136 0, fwV 96 1]
def taEd : List (SBool × Bool) := [(.or (.cmp .ult .W64 (.var 0) (.lit 7)) (.cmp .eq .W64 (.var 0) (.lit 7)), true)]
def toTaE : To where
  stop := .call Field.MultilinearEqTable.entryLabel 1943
  rsp := 8
  regs := same [.r13] ++ [(.rdi, .ptr 0 104), (.rsi, .var 1), (.rdx, .lit 8)]
def taF : SState := vS [] [] [(.rsp, .ptr 0 16)] [fwV 112 0, fwV 120 1]
def toTaF : To where
  stop := .call newLabel 1949
  rsp := 8
  regs := same [.r13] ++ [(.rbx, .var 0), (.r15, .ptr 0 272), (.rdi, .ptr 0 272), (.rsi, .var 0), (.rdx, .var 1)]
def taG : SState := vS [] [] [(.rsp, .ptr 0 16)] [fwV 136 0, fwV 96 1]
def toTaG : To where
  stop := .call Field.MultilinearEqTable.entryLabel 1955
  rsp := 8
  regs := same [.r13, .rbx, .r15] ++ [(.rdi, .ptr 0 456), (.rsi, .bin .add .W64 (.var 1) (.lit 192)), (.rdx, .bin .add .W64 (.var 0) (.lit 18446744073709551608))]
def taH : SState := withB [frAl] (withV [] (libS "free" [fwV 104 0, fwV 272 1, fwV 280 2, fwV 288 3, fwV 296 4, fwV 304 5, fwV 312 6, fwV 320 7, fwV 456 8, fwV 464 9, fwV 472 10]))
def toTaH : To where
  stop := .call "free" 1968
  rsp := 8
  regs := same [.r13, .r15] ++ [(.rdi, .reg .rbx)]
  words := [(0, 192, .var 1), (0, 200, .var 2), (0, 208, .var 3), (0, 216, .var 4), (0, 224, .var 5), (0, 232, .var 6), (0, 240, .var 7), (0, 416, .var 8), (0, 424, .var 9), (0, 432, .var 10)]
  fr := [(192, 248), (416, 440)]

end

public section

theorem oktaA : walkOk [1923] 1883 taA [] [toTaA] = true := by decide +kernel
theorem oktaB : walkOk [1925] 1924 taB [] [toTaB] = true := by decide +kernel
theorem oktaC : walkOk [1928] 1925 taC [] [toTaC] = true := by decide +kernel
theorem oktaD : walkOk [1937] 1928 taD [] [toTaD] = true := by decide +kernel
theorem oktaE : walkOk [3564] 1937 taE taEd [toTaE] = true := by decide +kernel
theorem oktaF : walkOk [] 1943 taF [] [toTaF] = true := by decide +kernel
theorem oktaG : walkOk [] 1949 taG [] [toTaG] = true := by decide +kernel
theorem oktaH : walkOk [1968] 1955 taH zero0 [toTaH] = true := by decide +kernel
theorem call1942 : (1942, some Field.MultilinearEqTable.entryLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel
theorem call1948 : (1948, some newLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel
theorem call1954 : (1954, some Field.MultilinearEqTable.entryLabel) ∈ callsIn openCode 0 openCode.length := by decide +kernel
theorem code1923 : openCode[1923]? = some (divbDir .rcx) := by decide +kernel
theorem clz49 : UnOp.apply .clz .W64 (BitVec.ofNat 64 49) = BitVec.ofNat 64 58 := by decide +kernel

theorem nat_to {v : Nat} (h : v < 2 ^ 64) : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem FW.at {c : OCall} {m : MachineData} {o v : Nat} (h : FW c m o v) : WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 v := by rw [FW, of_eq] at h; exact h

theorem FW.atv {c : OCall} {m : MachineData} {o v : Nat} (h : FW c m o v) (hv : v < 2 ^ 64) : WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (BitVec.ofNat 64 v).toNat := by rw [nat_to hv]; exact h.at

theorem fw_of {c : OCall} {m : MachineData} {o v : Nat} (h : WordAt m.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 v) : FW c m o v := by rw [FW, of_eq]; exact h

/-- `8` less, as the code adds `2^64 - 8`. -/
theorem sub8_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.vars 0 = BitVec.ofNat 64 n) (h8 : 8 ≤ n) (hn : n < 2 ^ 64) : (Sym.bin .add .W64 (.var 0) (.lit 18446744073709551608)).eval env = BitVec.ofNat 64 (n - 8) := by
  rw [ev_bin, ev_lit, ev_var, h, ProverX64V3Clmul.Trace.add_ofNat_apply]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem point_el {rs : List E} {i : Nat} (h : i < rs.length) : rs.getD i 0 = rs[i] := by simp [List.getD_eq_getElem?_getD, h]

section
variable {c : OCall} {inP ptP : BitVec 64} {x : StepState} {m m' : MachineData} {dr : List (Nat × Nat)} {bl : List Region} {Q : TabPtrs}

theorem inputsT_len (c : OCall) : c.inputsT.toList.length = 4096 := by
  rw [Array.length_toList]
  exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [shape_slotLog]; norm_num)

/-- **It stays** across what writes none of its words and blocks. -/
theorem StepsKept.keep (h : StepsKept c inP ptP x m) (hl : x.rs.length = c.nv) (Y : Stay c bl dr m.dmem m'.dmem) (hb : ∀ b ∈ c.baseB inP ptP, b ∈ bl) (ho : ((skOff.all fun o ↦ okF dr o 8) && okF dr 736 24) = true) : StepsKept c inP ptP x m' := by
  rw [Bool.and_eq_true, List.all_eq_true] at ho
  have t : ∀ {o v : Nat}, o ∈ skOff → FW c m o v → FW c m' o v := fun hm hw ↦ Y.fw (ho.1 _ hm) hw
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, g, ⟨p1, p2, p3, p4⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, i1⟩ := h
  exact ⟨⟨t (by decide) a1, t (by decide) a2, t (by decide) a3, t (by decide) a4, t (by decide) a5⟩, ⟨t (by decide) b1, t (by decide) b2, t (by decide) b3, t (by decide) b4⟩, t (by decide) c1, t (by decide) c2, t (by decide) c3, Y.es ho.2 g,
    ⟨t (by decide) p1, t (by decide) p2, t (by decide) p3, Y.blk (b := (ptP, 24 * c.nv)) (hb _ (by simp [OCall.baseB])) (by rw [hl]) p4⟩, ⟨t (by decide) d1, t (by decide) d2, t (by decide) d3⟩, ⟨t (by decide) e1, t (by decide) e2, t (by decide) e3⟩,
    Y.blk (b := (inP, 98304)) (hb _ (by simp [OCall.baseB])) (by rw [inputsT_len]) i1⟩

theorem TabsKept.keep {rs : List E} (h : TabsKept c Q rs m) (Y : Stay c bl dr m.dmem m'.dmem) (hb : ∀ b ∈ Q.blocks c, b ∈ bl) (ho : (tkOff.all fun o ↦ okF dr o 8) = true) : TabsKept c Q rs m' := by
  rw [List.all_eq_true] at ho
  have t : ∀ {o v : Nat}, o ∈ tkOff → FW c m o v → FW c m' o v := fun hm hw ↦ Y.fw (ho _ hm) hw
  obtain ⟨a1, a2, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨d1, d2, d3⟩, n1, e1⟩ := h
  exact ⟨t (by decide) a1, t (by decide) a2, ⟨t (by decide) b1, t (by decide) b2, t (by decide) b3, t (by decide) b4, t (by decide) b5, t (by decide) b6, t (by decide) b7⟩, ⟨t (by decide) d1, t (by decide) d2, t (by decide) d3⟩,
    fun e he h hh i hi ↦ (Y.bl (Q.nbP, 49152) (hb _ (by simp [TabPtrs.blocks])) _ (inRange_of_lt _ (show 64 * e + 32 * h + i < 49152 by omega))).trans (n1 e he h hh i hi),
    e1.same Y.bl (hb _ (by simp [TabPtrs.blocks])) (Nat.le_refl _)⟩

/-- What a call keeps of the frame and of the blocks. -/
theorem Kp.stay [Kraken.Labels] {σ σ' : RtState} {G D : BitVec 64 → Prop} {st st' : MachineState} (h : Kp c σ dr G D σ' st st') (hB : BlSame bl st.data.dmem st'.data.dmem) : Stay c bl dr st.data.dmem st'.data.dmem := ⟨fun j hj ho ↦ h.lst.frame j hj ho, hB⟩

/-- The ranges may grow, and the blocks may be fewer. -/
theorem Stay.fit {bl' : List Region} {dr' : List (Nat × Nat)} {d d' : DataMem} (h : Stay c bl dr d d') (hb : ∀ b ∈ bl', b ∈ bl) (hd : (dr.all fun x ↦ dr'.any fun y ↦ decide (y.1 ≤ x.1) && decide (x.2 ≤ y.2)) = true) : Stay c bl' dr' d d' :=
  (h.mono hb (fun _ h ↦ h)).widen fun x hx ↦ by
    have := List.all_eq_true.mp hd x hx
    simpa only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] using this

theorem LowAt.low_keep {loP : BitVec 64} (H : LowAt c inP ptP x loP m) (hl : x.rs.length = c.nv) (Y : Stay c ((loP, 6144) :: c.baseB inP ptP) dr m.dmem m'.dmem)
    (ho : ((skOff.all fun o ↦ okF dr o 8) && okF dr 736 24 && [800, 808, 88, 96, 104].all fun o ↦ okF dr o 8) = true) :
    StepsKept c inP ptP x m' ∧ FW c m' 800 c.n ∧ FW c m' 808 64 ∧ (FW c m' 88 256 ∧ FW c m' 96 loP.toNat ∧ FW c m' 104 256) ∧ EsF m'.dmem loP 256 (ProverAsm.Mle.eqWeight (x.rs.take 8)) := by
  rw [Bool.and_eq_true] at ho
  have t : ∀ {o v : Nat}, o ∈ [800, 808, 88, 96, 104] → FW c m o v → FW c m' o v := fun hm hw ↦ Y.fw (List.all_eq_true.mp ho.2 _ hm) hw
  exact ⟨H.kept.keep hl Y (fun _ h ↦ List.mem_cons_of_mem _ h) ho.1, t (by decide) H.n, t (by decide) H.slots, ⟨t (by decide) H.vec.1, t (by decide) H.vec.2.1, t (by decide) H.vec.2.2⟩, H.tab.same Y.bl (List.mem_cons_self ..) (by decide)⟩

end

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {d : MachineData}

/-- A part of a block is apart from a part of the frame. -/
theorem ORun.frame_block (he : OEntry c) (R : ORun c lines bl sp pf pv σ d) {b : Region} (hb : b ∈ bl) {a : BitVec 64} {n o m : Nat} (hm : 0 < m) (hn : 0 < n) (ho : o + m ≤ 840) (hin : ∀ q, InRange a n q → InRange b.1 b.2 q) :
    Apart (c.l + BitVec.ofNat 64 o) m a n :=
  ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes hm hn fun i hi h ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
    rw [Prove.add_add_ofNat] at e
    refine (R.block_off he hb (hin _ (inRange_of_lt a hi))).1 ?_
    rw [e]
    exact he.stk_ret (he.frameOk.1.frame_stack (by show o + j < 840; omega))

end

section
variable [Host] {k S Sq Sf i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {inP ptP : BitVec 64} {x : StepState}

/-- **A walk from a place**, with the facts `bd` on its terms, to any end. -/
theorem AtL.goB {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : OEntry c) (H : AtL k c lines bl sp pf pv σ i st)
    (rs : List (BitVec 64 × Nat)) (ro : List Nat) (vs : Nat → BitVec 64) (ret : BitVec 64) {ss : List Nat} {known : List (Reg64 × Sym)} {ws : List Write} {lb : List (Label × Nat)} {al : List (Sym × Nat × Int)}
    {bd : List (Sym × Nat)} {dead : List (SBool × Bool)} {Ts : List To}
    (hw : ∃ lv, run code jt cuts i (withB bd (withV [] (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al))) = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true) (hs : RegionsOk ss rs)
    (hrs : AllOf (Reg1 c.dc st.data) rs) (hap : ∀ i j a b, rs[i]? = some a → rs[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2)
    (hk : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (VEnv st.data c.dc rs ro vs ret)) known)
    (hws : AllOf (fun w ↦ WordAt st.data.dmem ((VEnv st.data c.dc rs ro vs ret).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv st.data c.dc rs ro vs ret)).toNat) ws)
    (hlb : AllOf (fun p ↦ (VEnv st.data c.dc rs ro vs ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec) lb)
    (hal : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs ret) = (VEnv st.data c.dc rs ro vs ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hbd : AllOf (fun p ↦ (p.1.eval (VEnv st.data c.dc rs ro vs ret)).toNat < p.2) bd)
    (hd : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs ret) ≠ p.2) dead)
    (hret : AllOf (fun T ↦ T.stop.RetOk (VEnv st.data c.dc rs ro vs ret) k) Ts) (hB : AllOf (fun T ↦ ∀ q, T.Heap (VEnv st.data c.dc rs ro vs ret) q → Ours c bl q) Ts)
    {R : MachineState → Prop} (cont : AllOf (fun T ↦ ∀ st', Went k c lines bl sp pf pv σ (VEnv st.data c.dc rs ro vs ret) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data → Eventually (step1 Host.exe) R st') Ts) :
    Eventually (step1 Host.exe) R st := by
  have L := H.run.lst he H.rsp H.df
  have h0 : Match (VEnv st.data c.dc rs ro vs ret) (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al) st.data :=
    vS_match hs (fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact H.rsp
      · exact mem_of_allOf hk hp) (fun w hw ↦ mem_of_allOf hws hw) (fun p hp ↦ mem_of_allOf hlb hp) fun p hp ↦ mem_of_allOf hal hp
  have h1 : Match (VEnv st.data c.dc rs ro vs ret) (withB bd (withV [] (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al))) st.data :=
    { h0 with vregs := fun r ls h ↦ absurd (vlookup_mem h) List.not_mem_nil, bounds := fun x n hx ↦ mem_of_allOf hbd hx }
  exact H.run.goD hp he H.rsp H.df H.pc (env := VEnv st.data c.dc rs ro vs ret) rfl rfl rfl (L.wfV (fun e he ↦ mem_of_allOf hrs he) hap) h1 (fun p hp ↦ mem_of_allOf hd hp) hw (fun T hT ↦ mem_of_allOf hret hT)
    (fun T hT ↦ mem_of_allOf hB hT) fun T hT st' W ↦ mem_of_allOf cont hT st' W (W.base he H.toBase (mem_of_allOf hB hT))

/-- **A call of `free`** on a block in the middle, and how far the run is. -/
theorem AtCall.freeAt {R : MachineState → Prop} (L : Lib c S) (he : OEntry c) {j : Nat} {l1 l2 : List Region} {b : Region} (h0 : Reaches s st) (H : AtCall k c lines (l1 ++ b :: l2) sp pf pv σ "free" j st) (hdi : reg st.data .rdi = b.1)
    (cont : ∀ st' σ', AtL k c lines (l1 ++ l2) sp pf pv σ' j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Stay c (l1 ++ l2) [(0, 16)] st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  withReach (P := fun st' ↦ ∃ σ', AtL k c lines (l1 ++ l2) sp pf pv σ' j st' ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Stay c (l1 ++ l2) [(0, 16)] st.data.dmem st'.data.dmem)
    (fun _ hR ↦ H.freeMid L he h0 hdi fun st' σ' h1 h2 h3 ↦ hR st' ⟨σ', h1, h2.regs, h2.stay h3⟩) fun st' ⟨σ', h1, h2, h3⟩ hre ↦ cont st' σ' h1 h2 h3 (h0.trans hre)

/-- **A division of bytes at a place.** -/
theorem AtL.divb (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines bl sp pf pv σ i st) {r : Reg64} (hc : openCode[i]? = some (divbDir r)) {a b : Nat} (hax : reg st.data .rax = BitVec.ofNat 64 a) (hr : reg st.data r = BitVec.ofNat 64 b)
    (ha : a < 256) (hb0 : 0 < b) (hb : b < 256) {R : MachineState → Prop} (cont : ∀ st', AtL k c lines bl sp pf pv σ (i + 1) st' → (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) → (reg st'.data .rax).setWidth 8 = BitVec.ofNat 8 (a / b) →
      Reaches st st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [] (fun _ ↦ 0)
  have hm : Match env (init []) st.data := match_ofMachine trivial trivial trivial trivial trivial
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := H.pc
  subst hpc
  have e1 : (d.regs.get (.low .rax .W16)).toNat = a := by
    rw [get_low, show d.regs.get64 .rax = _ from hax, toNat_low, BitVec.toNat_ofNat]
    simp only [Width.bits]; omega
  have e2 : (d.regs.get (.low r .W8)).toNat = b := by
    rw [get_low, show d.regs.get64 r = _ from hr, toNat_low, BitVec.toNat_ofNat]
    simp only [Width.bits]; omega
  refine (eventually_reaches (step_divb (placed_infix hp hc) hm (fun h ↦ by rw [h] at e2; simp at e2; omega) (by rw [e1, e2]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha))).bind fun st' ⟨⟨h1, h2, h3, _, _, h6⟩, hre⟩ ↦ ?_
  rw [e1, e2] at h3
  have hd : ∀ q, st'.data.dmem.get? q = d.dmem.get? q := fun q ↦ by rw [h6]
  have hrsp : reg st'.data .rsp = reg d .rsp := h2.regs .rsp (.reg .rsp) rfl
  have hR : ORun c lines bl sp pf pv σ st'.data := H.run.write he (fun q hq ↦ by rw [hd]; exact hq) (Wk := fun _ ↦ False) (fun q _ ↦ hd q) fun _ h ↦ h.elim
  exact cont st' ⟨⟨hrsp.trans H.rsp, h2.df.trans H.df, fun p hp ↦ (H.saved p hp).of_agree fun i _ ↦ hd _, hR⟩, h1⟩ hd h3 hre

/-- The run's blocks at the end of the stretch. -/
@[expose] def tabsBl (c : OCall) (inP ptP : BitVec 64) (Q : TabPtrs) : List Region := Q.blocks c ++ c.baseB inP ptP

/-- What the stretch writes of the frame. -/
abbrev taR : List (Nat × Nat) := [(0, 16), (104, 128), (192, 248), (272, 328), (416, 440), (456, 480), (512, 520), (544, 552), (816, 832)]

theorem point_lt (he : OEntry c) : c.nv < 59 := by
  have h2 : 64 * 2 ^ c.nv < 2 ^ 64 := by
    have h := he.colAt.2.2.1
    rw [Array.length_toList, he.facts.column] at h
    have h1 : 8 * (64 * 2 ^ c.nv) ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left ..) h
    have h2 : 0 < 2 ^ c.nv := Nat.two_pow_pos _
    omega
  have h3 : 2 ^ c.nv < 2 ^ 59 := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3

/-- **From `StepsCut` to the table of the low coordinates.** -/
theorem StepsCut.lowTab (L : SliceLib c S Sq Sf) (hp : Placed openCode k) (he : OEntry c) (H : StepsCut c lines inP ptP x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1883)) (h0 : Reaches s st)
    (cont : ∀ st' σ' lines' loP, AtL k c lines' ((loP, 6144) :: c.baseB inP ptP) sp pf pv σ' 1943 st' → LowAt c inP ptP x loP st'.data → Stay c (c.baseB inP ptP) taR st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') :
    Eventually (step1 Host.exe) (OutL k s A) st := by
  have hP := he.facts.steps
  have hrl : x.rs.length = c.nv := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  have hnv : c.nv = c.P + 4 := rfl
  have A0 : AtL k c lines (c.baseB inP ptP) sp pf pv σ 1883 st := H.body.atL hpc
  have K0 : StepsKept c inP ptP x st.data := ⟨H.wordsA, H.wordsC, H.wordsD.cwLen, H.wordsD.bwLen, H.wordsB.inLen, H.wordsB.gamma, H.point, H.onInputs, H.onInstance, H.inputs⟩
  have hnv59 := point_lt he
  have hn63 : 2 ^ c.nv < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  -- The number of slots.
  refine A0.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) (walkOk.ex oktaA) trivial rfl trivial ap_nil trivial ⟨H.wordsB.depth.at, trivial⟩ trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s1 A1 W1 ↦ ?_, trivial⟩
  have Y1 : Stay c (c.baseB inP ptP) taR st.data.dmem s1.data.dmem := (stay_of he A0.run W1.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)
  have e1 : reg s1.data .rax = BitVec.ofNat 64 24 := (W1.regs (.rax, taAx) (by simp [toTaA])).trans (by
    show UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (reg st.data .rax) (BitVec.ofNat 64 24)) = _
    show ext .W32 ((low .W8 (BinOp.apply .merge .W8 (reg st.data .rax) (BitVec.ofNat 64 24))).zeroExtend _) = _
    rw [show low .W8 (BinOp.apply .merge .W8 (reg st.data .rax) (BitVec.ofNat 64 24)) = low .W8 (BitVec.ofNat 64 24) from ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.low8_merge _ _]
    rfl)
  refine A1.divb hp he code1923 e1 (W1.regs (.rcx, .lit 12) (by simp [toTaA])) (by decide) (by decide) (by decide) fun s2 A2 hm2 ax2 r2 ↦ ?_
  have Y2 : Stay c (c.baseB inP ptP) taR s1.data.dmem s2.data.dmem := ⟨fun j _ _ ↦ hm2 _, fun _ _ q _ ↦ hm2 q⟩
  refine A2.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) (walkOk.ex oktaB) trivial rfl trivial ap_nil trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s3 A3 W3 ↦ ?_, trivial⟩
  have Y3 : Stay c (c.baseB inP ptP) taR s2.data.dmem s3.data.dmem := (stay_of he A2.run W3.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)
  have e3 : reg s3.data .rax = 2#64 := (W3.regs (.rax, .un (.zext .W8) .W32 (.reg .rax)) (by simp [toTaB])).trans (by
    show UnOp.apply (.zext .W8) .W32 (reg s2.data .rax) = _
    have ax2 : low .W8 (reg s2.data .rax) = 2#8 := ax2
    show ext .W32 ((low .W8 (reg s2.data .rax)).zeroExtend _) = _
    rw [ax2]; rfl)
  refine A3.goW hp he [] (fun _ ↦ 0) (ro := []) (dead := []) (walkOk.ex oktaC) trivial rfl trivial ap_nil ⟨e3, trivial⟩ trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s4 A4 W4 ↦ ?_, trivial⟩
  have Y4 : Stay c (c.baseB inP ptP) taR s3.data.dmem s4.data.dmem := (stay_of he A3.run W4.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)
  have e4 : reg s4.data .rax = BitVec.ofNat 64 49 := W4.regs (.rax, .lit 49) (by simp [toTaC])
  have Y04 := Y1.trans (Y2.trans (Y3.trans Y4))
  refine A4.goW hp he [] (vals [BitVec.ofNat 64 c.n]) (ro := []) (dead := []) (walkOk.ex oktaD) trivial rfl trivial ap_nil trivial ⟨(Y04.fw (by decide) H.wordsB.steps : FW c _ 544 c.n).atv (by show 2 ^ c.nv < 2 ^ 64; omega), trivial⟩ trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s5 A5 W5 ↦ ?_, trivial⟩
  have Y5 : Stay c (c.baseB inP ptP) taR s4.data.dmem s5.data.dmem := (stay_of he A4.run W5.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)
  have eLg : taLg.eval (VEnv s4.data c.dc [] [] (vals [BitVec.ofNat 64 c.n])) = 6#64 := by
    show BitVec.ofNat 64 64 - UnOp.apply .clz .W64 (reg s4.data .rax) = _
    rw [e4, clz49]; decide
  have n5 : FW c s5.data 800 c.n := by rw [FW, of_eq, ← nat_to (show c.n < 2 ^ 64 by show 2 ^ c.nv < 2 ^ 64; omega)]; exact W5.fw (o := 816) (v := .var 0) (by simp [toTaD]) rfl
  have m5 : FW c s5.data 808 64 := by
    rw [FW, of_eq]
    refine W5.fw (o := 824) (v := .bin .shl .W64 (.lit 1) taLg) (by simp [toTaD]) (x := 64#64) ?_
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (taLg.eval _) = _
    rw [eLg]; decide
  have r5 : reg s5.data .r13 = 6#64 := (W5.regs (.r13, taLg) (by simp [toTaD])).trans eLg
  have Y05 := Y04.trans Y5
  have K5 := K0.keep hrl Y05 (fun _ h ↦ h) (by decide)
  have h5 := h0.trans (W1.reach.trans (r2.trans (W3.reach.trans (W4.reach.trans W5.reach))))
  have hpt : EsF s5.data.dmem ptP c.nv fun i ↦ x.rs.getD i 0 := hrl ▸ esF_of K5.point.vals
  have mpt : (ptP, 24 * c.nv) ∈ c.baseB inP ptP := by simp [OCall.baseB]
  have hnwP : NoWrap ptP (24 * c.nv) := (A5.run.block_reg he mpt).2.2.1
  -- The table of the low coordinates.
  refine A5.go hp he [] [] (vals [BitVec.ofNat 64 c.nv, ptP]) (Host.addrOf (k + 1943)).toBitVec (known := []) (dead := taEd) (walkOk.ex oktaE) trivial trivial ap_nil trivial ⟨K5.point.len.atv (by omega), K5.point.ptr.at, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨rfl, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun s6 W6 _ ↦ ?_, trivial⟩
  · show (decide (BitVec.ofNat 64 c.nv < BitVec.ofNat 64 7) || decide (BitVec.ofNat 64 c.nv = BitVec.ofNat 64 7)) ≠ true
    rw [Ne, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.lt_def, ← BitVec.toNat_inj, nat_to (by omega), nat_to (by decide)]
    omega
  have A6 := W6.call he A5 (ours0 rfl) (l := Field.MultilinearEqTable.entryLabel) (j := 1943) rfl rfl
  have Y6 : Stay c (c.baseB inP ptP) [(0, 16), (104, 128)] s5.data.dmem s6.data.dmem := (stay_of he A5.run W6.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩).fit (fun _ h ↦ h) (by decide)
  have h8 : (x.rs.take 8).length = 8 := by rw [List.length_take]; omega
  have pt6 : EsF s6.data.dmem ptP c.nv fun i ↦ x.rs.getD i 0 := hpt.same Y6.bl mpt (Nat.le_refl _)
  refine A6.eqTable L.eq L.eqS he (h5.trans W6.reach) call1942 (xs := x.rs.take 8) (by omega) (by rw [h8]; exact L.eqF8) (o := 104) (W6.regs (.rdi, .ptr 0 104) (by simp [toTaE]) |>.trans (ev_ptrV 104)) (by decide) (by decide) (a := ptP) (W6.regs (.rsi, .var 1) (by simp [toTaE]))
    (by rw [h8]; exact W6.regs (.rdx, .lit 8) (by simp [toTaE])) (A6.run.block_area he A6.rsp A6.df (by rw [h8]; exact L.eqF8) mpt (by rw [h8]; show 192 ≤ 24 * c.nv; omega))
    (.inl (A6.run.frame_block he mpt (by decide) (by rw [h8]; decide) (by decide) fun q hq ↦ by rw [h8] at hq; have := inRange_sub (o := 0) (n := 24 * c.nv) (by rwa [show ptP + BitVec.ofNat 64 0 = ptP from BitVec.add_zero _]) (by omega); exact this))
    (fun i hi ↦ by
      have hi' : i < 8 := h8 ▸ hi
      have := pt6 i (by omega)
      simp only [List.getElem_take]
      dsimp only at this; rwa [point_el (show i < x.rs.length by omega)] at this) fun s7 σ7 lines7 loP A7 K7 w1 w2 w3 t7 al7 B7 r7 ↦ ?_
  have Y7 : Stay c (c.baseB inP ptP) [(0, 16), (104, 128)] s6.data.dmem s7.data.dmem := (K7.stay B7).fit (fun _ h ↦ h) (by decide)
  rw [h8] at A7 w1 w3 t7
  have r7' : reg s7.data .r13 = 6#64 := (K7.regs .r13 rfl).trans ((W6.regs (.r13, .reg .r13) (by simp [toTaE, same])).trans r5)
  have Y57 := Y6.trans Y7
  exact cont s7 σ7 lines7 loP A7 ⟨K5.keep hrl Y57 (fun _ h ↦ h) (by decide), r7', Y57.fw (by decide) n5, Y57.fw (by decide) m5, ⟨fw_of w1, fw_of w2, fw_of w3⟩, t7⟩ (Y05.trans (Y57.fit (fun _ h ↦ h) (by decide))) r7

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.StepsCut.lowTab
