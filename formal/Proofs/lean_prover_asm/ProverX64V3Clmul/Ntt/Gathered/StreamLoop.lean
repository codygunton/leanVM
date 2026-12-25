module

public import ProverX64V3Clmul.Ntt.Gathered.Rows
public import ProverX64V3Clmul.Ntt.Gathered.StreamSite
public import ProverX64V3Clmul.Ntt.Gathered.Word
public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Bus.X64.Kit

/-!
# `GatheredPass::run`'s closure: a streamed drain copies the group

For any copy of the loops (`StreamSite`) and any `R` rows of `K` lines apart (`SOk`): from the first row's head
(`Row` at `0`) the machine reaches the exit with every line of the buffer at its place in the window (`Fin`), no
other byte of memory changed, and the registers `keep`, R15 and RSP kept (`stream_loop`). One iteration of each loop:
`row_head`, `line_step` (64 bytes by two `vmovntdq`), `row_tail`.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

@[expose] public section

/-- No byte unstated. -/
def NoStk (_ : BitVec 64) : Prop := False

/-- **A streamed drain's data**: RSP `F`, the pass, the group's first word `D0` in the window and `B0` in the buffer,
the rows' stride `RS` and the lines' `ps` in words, `R` rows of `K` lines, the frame's word `fv` the head reads, the
memory `d0` at the loops' start, line `q` from `src q` to `dst q`, the kept registers' values. -/
structure SArgs where
  F : BitVec 64
  pass : BitVec 64
  D0 : BitVec 64
  B0 : BitVec 64
  RS : Nat
  ps : Nat
  K : Nat
  R : Nat
  fv : BitVec 64
  d0 : DataMem
  dst : Nat → BitVec 64
  src : Nat → BitVec 64
  r0 : Reg64 → BitVec 64

/-- **A word the loops read**: `v` at `a` in `d0`, off the lines' places. -/
structure SWord (x : SArgs) (a v : BitVec 64) : Prop where
  nw : NoWrap a 8
  val : Wd x.d0 a v
  off : ∀ q < x.R * x.K, ∀ i < 8, ¬ InRange (x.dst q) 64 (a + BitVec.ofNat 64 i)

/-- **The loops' hypotheses**: the lines apart, their places `64`-byte ranges the code computes, 32-aligned; the
words read. -/
structure SOk (L : StreamSite) (x : SArgs) : Prop where
  kPos : 0 < x.K
  lt : 64 * (x.R * x.K) < 2 ^ 64
  pieces : Pieces x.dst x.src 64 (x.R * x.K) NoStk
  dstE : ∀ i < x.R, ∀ j < x.K, x.dst (i * x.K + j) = x.D0 + BitVec.ofNat 64 (8 * (i * x.RS + j * x.ps))
  srcE : ∀ q < x.R * x.K, x.src q = x.B0 + BitVec.ofNat 64 (64 * q)
  dmap : ∀ q < x.R * x.K, Mapped x.d0 (x.dst q) 64
  smap : ∀ q < x.R * x.K, Mapped x.d0 (x.src q) 64
  dnw : ∀ q < x.R * x.K, NoWrap (x.dst q) 64
  snw : ∀ q < x.R * x.K, NoWrap (x.src q) 64
  al : ∀ q < x.R * x.K, (x.dst q).toNat % 32 = 0
  psw : SWord x (x.pass + BitVec.ofNat 64 184) (BitVec.ofNat 64 x.ps)
  fw : SWord x (x.F + BitVec.ofNat 64 L.fo) x.fv
  fst : L.st = none → x.fv = BitVec.ofNat 64 x.RS
  fre : L.reload = true → x.fv = x.pass

/-- **What the loops keep** at row `i`, the first `n` lines copied. -/
structure Mid (L : StreamSite) (x : SArgs) (i n : Nat) (d : MachineData) : Prop where
  lt : i < x.R
  rsp : reg d .rsp = x.F
  rax : reg d .rax = BitVec.ofNat 64 ((x.R - i) * x.K)
  rcx : reg d .rcx = BitVec.ofNat 64 x.K
  rdx : reg d .rdx = x.D0
  rsi : reg d .rsi = BitVec.ofNat 64 (64 * x.K)
  c : reg d L.c = BitVec.ofNat 64 i
  keep : ∀ r ∈ L.keep, reg d r = x.r0 r
  df : d.df = false
  mem : Copied x.d0 x.dst x.src 64 NoStk n d.dmem

/-- **At row `i`'s head.** -/
structure Row (L : StreamSite) (x : SArgs) (i : Nat) (d : MachineData) : Prop extends Mid L x i (i * x.K) d where
  e : reg d L.e = x.B0 + BitVec.ofNat 64 (64 * (i * x.K))
  st : ∀ r, L.st = some r → reg d r = BitVec.ofNat 64 x.RS
  r15 : L.reload = false → reg d .r15 = x.pass

/-- **In row `i`**, `n` lines copied: the row's end, the stride saved, the pass. -/
structure Ln (L : StreamSite) (x : SArgs) (i n : Nat) (d : MachineData) : Prop extends Mid L x i n d where
  e : reg d L.e = x.B0 + BitVec.ofNat 64 (64 * ((i + 1) * x.K))
  tmp : L.st.isSome → reg d L.tmp = BitVec.ofNat 64 x.RS
  r15 : reg d .r15 = x.pass

/-- **At line `j` of row `i`.** -/
structure Line (L : StreamSite) (x : SArgs) (i j : Nat) (d : MachineData) : Prop extends Ln L x i (i * x.K + j) d where
  jlt : j < x.K
  r9 : reg d .r9 = x.B0 + BitVec.ofNat 64 (64 * (i * x.K + j))
  r10 : reg d .r10 = x.D0 + BitVec.ofNat 64 (8 * (i * x.RS))
  r11 : reg d .r11 = BitVec.ofNat 64 j

/-- **After the last row**: every line copied. -/
structure Fin (L : StreamSite) (x : SArgs) (d : MachineData) : Prop where
  rsp : reg d .rsp = x.F
  r15 : reg d .r15 = x.pass
  keep : ∀ r ∈ L.keep, reg d r = x.r0 r
  df : d.df = false
  mem : Copied x.d0 x.dst x.src 64 NoStk (x.R * x.K) d.dmem

end

public section

/-- `a + o - o` as a region's pointer: the base of a region at offset `o` above `a`. -/
theorem base_neg (a : BitVec 64) (o : Nat) : a + BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = a := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

/-- `a · b · 8` and `8 (a b)`. -/
theorem mul_8 (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b * BitVec.ofNat 64 8 =
    BitVec.ofNat 64 (8 * (a * b)) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm (a * b) 8]

section
variable {L : StreamSite} {x : SArgs}

/-- A word the loops read, in memory with the first lines copied. -/
theorem SWord.at {a v : BitVec 64} (h : SWord x a v) {n : Nat} {d : DataMem}
    (hC : Copied x.d0 x.dst x.src 64 NoStk n d) (hn : n ≤ x.R * x.K) : Wd d a v :=
  h.val.mono hC.same fun i hi hp ↦ hp.elim (fun ⟨q, hq, hin⟩ ↦ h.off q (by omega) i hi hin) id

theorem SOk.row_le (_hx : SOk L x) {i : Nat} (hi : i < x.R) : (i + 1) * x.K ≤ x.R * x.K := Nat.mul_le_mul_right _ hi

variable [Host] {code : List Directive} {k : Nat} (hp : Placed code k) (C : L.Code code) (hx : SOk L x)
include hp C hx

/-- **A row's head**: to its first line. -/
theorem row_head {i : Nat} {st : MachineState} (h : Row L x i st.data) (hpc : st.pc = Host.addrOf (k + L.head)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.inner) ∧ Line L x i 0 st'.data) st := by
  have hrow := hx.row_le h.lt
  have hle : i * x.K ≤ x.R * x.K := Nat.mul_le_mul_right _ (Nat.le_of_lt h.lt)
  have hv := hx.fw.at h.mem hle
  let E : Env := { Env.ofMachine st.data [(x.F + BitVec.ofNat 64 L.fo, 8)] with roRegions := [0] }
  have hb : E.regions[0]? = some (x.F + BitVec.ofNat 64 L.fo, 8) := rfl
  have hwf : E.WFRo := Env.wf_of_ro ⟨⟨hv.mapped, hx.fw.nw⟩, trivial⟩ fun r _ b _ n _ hr _ hb1 _ ↦ by
    match r with
    | 0 => exact absurd (List.mem_singleton_self 0) hr
    | _ + 1 => cases hb1
  have hrsp : (Sym.ptr 0 (-(L.fo : Int))).eval E = x.F := by
    show E.base 0 + BitVec.ofInt 64 (-(L.fo : Int)) = x.F
    rw [Env.base_eq hb, base_neg]
  have hm : Match E L.headS st.data :=
    match_ofMachine_ro (ro := [0]) ⟨rfl, trivial⟩ ⟨h.rsp.trans hrsp.symm, trivial⟩ trivial trivial trivial
  have hld : (Sym.load 0 0 8).eval E = x.fv := load_of_wd (by
    rw [Env.base_eq hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv)
  have hst : L.strideS.eval E = BitVec.ofNat 64 x.RS := by
    unfold StreamSite.strideS
    cases hs : L.st with
    | some r => exact h.st r hs
    | none => exact hld.trans (hx.fst hs)
  refine walk_cases hp C.wO hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp C.okO lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at this
    rw [this.1]; trivial
  · have hok := List.all_eq_true.mp C.okO lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true, Bool.or_eq_true] at hok
    obtain ⟨hs, hmem, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok
    rw [hs] at hpc'
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hkp : ∀ r ∈ L.headKeep, reg st'.data r = reg st.data r := fun r hr ↦ hm'.regs r _ (h8 r hr)
    have hk : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, L.c], reg st'.data r = reg st.data r := fun r hr ↦
      hkp r (List.mem_append_left _ hr)
    refine ⟨hpc', ⟨⟨⟨h.lt, (hm'.regs _ _ h1).trans hrsp, (hk _ (by simp)).trans h.rax, (hk _ (by simp)).trans h.rcx,
      (hk _ (by simp)).trans h.rdx, (hk _ (by simp)).trans h.rsi, (hk _ (by simp)).trans h.c,
      fun r hr ↦ (hkp r (List.mem_append_right _ hr)).trans (h.keep r hr), hm'.df.trans h.df, ?_⟩, ?_, fun hsome ↦ ?_,
      ?_⟩, hx.kPos, ?_, ?_, ?_⟩⟩
    · rw [hd]; exact h.mem
    · rw [show reg st'.data L.e = _ from hm'.regs _ _ h3, ev_add]
      show reg st.data .rsi + reg st.data L.e = _
      rw [BitVec.add_comm, h.e, h.rsi, NativeRustcX64.Sym.addr_add, Nat.succ_mul i, Nat.mul_add]
    · rcases h7 with h7 | h7
      · rw [Option.isNone_iff_eq_none] at h7; rw [h7] at hsome; cases hsome
      · exact (hm'.regs _ _ h7).trans hst
    · rw [show reg st'.data .r15 = _ from hm'.regs _ _ h6]
      unfold StreamSite.passS
      split
      · rename_i hr; exact hld.trans (hx.fre hr)
      · rename_i hr; exact h.r15 (by simpa using hr)
    · exact (hm'.regs _ _ h2).trans h.e
    · rw [show reg st'.data .r10 = _ from hm'.regs _ _ h4]
      unfold StreamSite.rowS'
      rw [ev_add, ev_mul, ev_mul, hst]
      show reg st.data .rdx + reg st.data L.c * _ * BitVec.ofNat 64 8 = _
      rw [h.rdx, h.c, mul_8]
    · exact hm'.regs _ _ h5

/-- **A line**: copied, then the next line or the row's tail. -/
theorem line_step {i j : Nat} {st : MachineState} (h : Line L x i j st.data)
    (hpc : st.pc = Host.addrOf (k + L.inner)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + L.inner) ∧ Line L x i (j + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + L.tail) ∧ Ln L x i ((i + 1) * x.K) st'.data)) st := by
  have hrow := hx.row_le h.lt
  have hjl := h.jlt
  have hq : i * x.K + j < x.R * x.K := by rw [Nat.succ_mul] at hrow; omega
  have hlt := hx.lt
  have hv := hx.psw.at h.mem (Nat.le_of_lt hq)
  let q := i * x.K + j
  have hsm : Mapped st.data.dmem (x.src q) 64 := fun u hu ↦ h.mem.kept _ (hx.smap q hq u hu)
  have hdm : Mapped st.data.dmem (x.dst q) 64 := fun u hu ↦ h.mem.kept _ (hx.dmap q hq u hu)
  let rs : List (BitVec 64 × Nat) := [(x.pass + BitVec.ofNat 64 184, 8), (x.src q, 64), (x.dst q, 64)]
  let E : Env := { Env.ofMachine st.data rs with roRegions := [0, 1] }
  have hb0 : E.regions[0]? = some (x.pass + BitVec.ofNat 64 184, 8) := rfl
  have hb1 : E.regions[1]? = some (x.src q, 64) := rfl
  have hb2 : E.regions[2]? = some (x.dst q, 64) := rfl
  have hap0 : Apart (x.dst q) 64 (x.pass + BitVec.ofNat 64 184) 8 :=
    apart_of_ne (by decide) (by decide) fun a ha b hb e ↦ hx.psw.off q hq b hb (e ▸ inRange_add' ha)
  have hap1 : Apart (x.dst q) 64 (x.src q) 64 :=
    apart_of_ne (by decide) (by decide) fun a ha b hb e ↦ hx.pieces.src_dst q hq q hq b hb (e ▸ inRange_add' ha)
  have hwf : E.WFRo := by
    refine Env.wf_of_ro ⟨⟨hv.mapped, hx.psw.nw⟩, ⟨hsm, hx.snw q hq⟩, ⟨hdm, hx.dnw q hq⟩, trivial⟩
      fun r r' b b' n n' hr hne h1 h2 ↦ ?_
    have hr' : r ∉ [0, 1] := hr
    match r, h1 with
    | 0, _ => exact absurd (by decide) hr'
    | 1, _ => exact absurd (by decide) hr'
    | 2, h1 =>
      cases h1
      match r', h2 with
      | 0, h2 => cases h2; exact hap0
      | 1, h2 => cases h2; exact hap1
      | 2, _ => exact absurd rfl hne
      | _ + 3, h2 => cases h2
    | _ + 3, h1 => cases h1
  have hr15 : (Sym.ptr 0 (-184)).eval E = x.pass := by
    show E.base 0 + BitVec.ofInt 64 (-((184 : Nat) : Int)) = x.pass
    rw [Env.base_eq hb0, base_neg]
  have hr9 : (Sym.ptr 1 0).eval E = x.src q := by
    show E.base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hds : StreamSite.dstS.eval E = x.dst q := by
    unfold StreamSite.dstS
    rw [ev_add, ev_mul, ev_mul, ev_lit]
    show reg st.data .r10 + reg st.data .r11 * E.load 0 0 8 * _ = _
    rw [load_of_wd (env := E) (r := 0) (o := 0) (v := BitVec.ofNat 64 x.ps) (by
      rw [Env.base_eq hb0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv), h.r10, h.r11, mul_8,
        NativeRustcX64.Sym.addr_add, ← Nat.mul_add]
    exact (hx.dstE i h.lt j hjl).symm
  have hal : ((Sym.bin .and .W64 (.ptr 2 0) (.lit 31)).eval E).toNat < 1 := by
    show (BinOp.apply .and .W64 (E.base 2 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    rw [Env.base_eq hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : Nat) ^ 5 = 32 from rfl, hx.al q hq]
    decide
  have hm : Match E StreamSite.innerS st.data := by
    refine match_ofMachine_ro (ro := [0, 1]) ⟨rfl, rfl, rfl, trivial⟩ ⟨h.r15.trans hr15.symm, ?_, trivial⟩ trivial
      ⟨hal, trivial⟩ ⟨?_, ?_, trivial⟩
    · exact (h.r9.trans (hx.srcE q hq).symm).trans hr9.symm
    · refine hds.trans ?_
      show _ = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show (Sym.bin .add .W64 (.lit 32) StreamSite.dstS).eval E = _
      rw [ev_add, hds, ev_lit, BitVec.add_comm]
      show _ = E.base 2 + BitVec.ofInt 64 32
      rw [Env.base_eq hb2]
      rfl
  have hmore : L.moreC.eval E = decide (j + 1 < x.K) := by
    unfold StreamSite.moreC
    show (!(SBool.cmp .eq .W64 (.ptr 1 64) (.reg L.e)).eval E) = _
    rw [ev_eq]
    have e1 : (Sym.ptr 1 64).eval E = x.B0 + BitVec.ofNat 64 (64 * (q + 1)) := by
      show E.base 1 + BitVec.ofNat 64 64 = _
      rw [Env.base_eq hb1, hx.srcE q hq, NativeRustcX64.Sym.addr_add, ← Nat.mul_succ]
    rw [e1, show (Sym.reg L.e).eval E = _ from h.e]
    have hiff : x.B0 + BitVec.ofNat 64 (64 * (q + 1)) = x.B0 + BitVec.ofNat 64 (64 * ((i + 1) * x.K)) ↔
        j + 1 = x.K := by
      rw [Nat.succ_mul i] at hrow ⊢
      refine ⟨fun he ↦ ?_, fun he ↦ by rw [show q + 1 = i * x.K + x.K by omega]⟩
      have := ofs_inj (by omega) (by omega) he
      omega
    by_cases hj1 : j + 1 = x.K
    · rw [decide_eq_true (hiff.mpr hj1), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false fun he ↦ hj1 (hiff.mp he), decide_eq_true (by omega)]; rfl
  refine walk_cases hp C.wI hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp C.okI lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at this
    rcases this.2 with h' | h' <;> rw [h'.2] <;> trivial
  have hok := List.all_eq_true.mp C.okI lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true, List.mem_range] at hok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hok
  have hkp : ∀ r ∈ L.innerKeep, reg st'.data r = reg st.data r := fun r hr ↦ hm'.regs r _ (h5 r hr)
  have hk : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r10, L.e, L.c], reg st'.data r = reg st.data r := fun r hr ↦
    hkp r (List.mem_append_left _ (List.mem_append_left _ hr))
  have hcopy : ∀ u < 64, st'.data.dmem.get? (x.dst q + BitVec.ofNat 64 u) =
      st.data.dmem.get? (x.src q + BitVec.ofNat 64 u) := fun u hu ↦ by
    have hbw := hm'.bytesAt_write hb2 (o := 8 * (u / 8)) (n := 8) (v := .load 1 (8 * (u / 8)) 8) (by omega)
      fun t ht ↦ by
        have := h7 (8 * (u / 8) + t) (by omega)
        rwa [show (8 * (u / 8) + t) / 8 = u / 8 by omega, show (8 * (u / 8) + t) % 8 = t by omega] at this
    have hb := hbw (u % 8) (by simp; omega)
    simp only [List.getElem_map, List.getElem_range] at hb
    have hl : (Sym.load 1 (8 * (u / 8)) 8).eval E =
        BitVec.ofNat 64 (wordOf st.data.dmem (x.src q + BitVec.ofNat 64 (8 * (u / 8))) 8) := by
      show E.load 1 _ 8 = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb1]
      rfl
    have hmap : Mapped st.data.dmem (x.src q + BitVec.ofNat 64 (8 * (u / 8))) 8 := fun t ht ↦ by
      rw [NativeRustcX64.Sym.addr_add]; exact hsm _ (by omega)
    rw [hl, ProverAsm.Bus.X64.byteOf_ofNat (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)),
      ← (show WordAt st.data.dmem _ 8 _ from ⟨hmap, rfl⟩).byte (by omega), NativeRustcX64.Sym.addr_add,
      NativeRustcX64.Sym.addr_add, Nat.div_add_mod] at hb
    exact hb
  have hsame : SameOutside st.data.dmem st'.data.dmem fun p ↦ InRange (x.dst q) 64 p ∨ NoStk p := by
    refine (hm'.sameOutside_within hwf h6).mono fun p ⟨qq, hqq, b, sz, hb, h1', h2'⟩ ↦ .inl ?_
    rw [List.mem_singleton] at hqq
    subst hqq
    rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have := hx.dnw q hq
    unfold NoWrap at this
    rw [NativeRustcX64.Sym.inRange_iff this]
    exact ⟨h1', h2'⟩
  have hC := h.mem.succ hx.pieces hq hcopy hsame (hm'.kept_ro hwf)
  have hln : ∀ n, n = i * x.K + j + 1 → Ln L x i n st'.data := fun n hn ↦ by
    subst hn
    refine ⟨⟨h.lt, (hm'.regs _ _ h4).trans h.rsp, (hk _ (by simp)).trans h.rax, (hk _ (by simp)).trans h.rcx,
      (hk _ (by simp)).trans h.rdx, (hk _ (by simp)).trans h.rsi, (hk _ (by simp)).trans h.c,
      fun r hr ↦ (hkp r (List.mem_append_right _ hr)).trans (h.keep r hr), hm'.df.trans h.df, hC⟩,
      (hk _ (by simp)).trans h.e, fun hs ↦ (hkp _ ?_).trans (h.tmp hs), (hm'.regs _ _ h3).trans hr15⟩
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [ite_eq_left hs]
    exact List.mem_singleton_self _
  rcases Bool.or_eq_true _ _ |>.mp h8 with h8 | h8 <;> simp only [Bool.and_eq_true, beq_iff_eq] at h8
  · rw [h8.1] at hc'
    rw [h8.2] at hpc'
    have hj1 := of_decide_eq_true (hmore.symm.trans hc'.1)
    refine .inl ⟨hpc', ⟨hln _ (by omega), hj1, ?_, ?_, ?_⟩⟩
    · rw [show reg st'.data .r9 = _ from hm'.regs _ _ h1]
      show E.base 1 + BitVec.ofNat 64 64 = _
      rw [Env.base_eq hb1, hx.srcE q hq, NativeRustcX64.Sym.addr_add, ← Nat.add_assoc, Nat.mul_add 64 (i * x.K + j) 1]
    · exact (hk _ (by simp)).trans h.r10
    · rw [show reg st'.data .r11 = _ from hm'.regs _ _ h2, ev_add]
      show reg st.data .r11 + BitVec.ofNat 64 1 = _
      rw [h.r11, ← BitVec.ofNat_add]
  · rw [h8.1] at hc'
    rw [h8.2] at hpc'
    have hj1 := of_decide_eq_false (hmore.symm.trans hc'.1)
    exact .inr ⟨hpc', hln _ (by rw [Nat.succ_mul i]; omega)⟩

/-- **A row's lines**, from line `j` to the row's tail. -/
theorem lines_loop {i : Nat} : ∀ (n j : Nat) (st : MachineState), x.K - j ≤ n → Line L x i j st.data →
    st.pc = Host.addrOf (k + L.inner) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.tail) ∧ Ln L x i ((i + 1) * x.K) st'.data) st
  | 0, j, _, hn, h, _ => absurd h.jlt (by omega)
  | n + 1, j, _, hn, h, hpc => (line_step hp C hx h hpc).bind fun st' h' ↦
    h'.elim (fun h' ↦ lines_loop n (j + 1) st' (by omega) h'.2 h'.1) fun h' ↦ .done _ h'

/-- **A row's tail**: the next row's head, or the exit after the last row. -/
theorem row_tail {i : Nat} {st : MachineState} (h : Ln L x i ((i + 1) * x.K) st.data)
    (hpc : st.pc = Host.addrOf (k + L.tail)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + L.head) ∧ Row L x (i + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + L.exit) ∧ Fin L x st'.data)) st := by
  have hrow := hx.row_le h.lt
  have hlt := hx.lt; have hi := h.lt; have hK := hx.kPos
  let E : Env := Env.ofMachine st.data []
  have hwf : E.WF := Env.wf_nil st.data
  have hm : Match E (init []) st.data := match_ofMachine (regions := []) trivial trivial trivial trivial trivial
  have hleft : StreamSite.leftS.eval E = BitVec.ofNat 64 ((x.R - (i + 1)) * x.K) := by
    unfold StreamSite.leftS
    rw [ev_sub]
    show reg st.data .rax - reg st.data .rcx = _
    rw [h.rax, h.rcx, show (x.R - i) * x.K = (x.R - (i + 1)) * x.K + x.K by
      rw [show x.R - i = x.R - (i + 1) + 1 by omega, Nat.succ_mul], BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hKle : x.K ≤ x.R * x.K := Nat.le_mul_of_pos_left _ (by omega)
  have hLle : (x.R - (i + 1)) * x.K ≤ x.R * x.K := Nat.mul_le_mul_right _ (by omega)
  have hnext : StreamSite.nextC.eval E = decide (i + 1 < x.R) := by
    unfold StreamSite.nextC
    show ((SBool.cmp .ult .W64 (.reg .rcx) StreamSite.leftS).eval E ||
      (SBool.cmp .eq .W64 (.reg .rcx) StreamSite.leftS).eval E) = _
    rw [ev_ult, ev_eq, hleft, show (Sym.reg .rcx).eval E = _ from h.rcx, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hl : i + 1 < x.R
    · have hge : x.K ≤ (x.R - (i + 1)) * x.K := Nat.le_mul_of_pos_left _ (by omega)
      rw [decide_eq_true hl, Bool.or_eq_true]
      rcases Nat.lt_or_eq_of_le hge with h' | h'
      · exact .inl (decide_eq_true h')
      · exact .inr (decide_eq_true (congrArg _ h'))
    · rw [decide_eq_false hl, show x.R - (i + 1) = 0 by omega, Nat.zero_mul, decide_eq_false (by omega),
        Bool.false_or]
      refine decide_eq_false fun he ↦ ?_
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega
  refine walk_cases hp C.wT hwf.toWFRo (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp C.okT lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at this
    rcases this.2 with h' | h' <;> rw [h'.2] <;> trivial
  have hok := List.all_eq_true.mp C.okT lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at hok
  obtain ⟨hmem, h1, h2, h3, h4, h5⟩ := hok
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hkp : ∀ r ∈ L.tailKeep, reg st'.data r = reg st.data r := fun r hr ↦ hm'.regs r _ (h4 r hr)
  have hk : ∀ r ∈ [Reg64.rcx, .rdx, .rsi, .rsp, .r15, L.e], reg st'.data r = reg st.data r := fun r hr ↦
    hkp r (List.mem_append_left _ hr)
  have hkeep : ∀ r ∈ L.keep, reg st'.data r = x.r0 r := fun r hr ↦
    (hkp r (List.mem_append_right _ hr)).trans (h.keep r hr)
  rcases Bool.or_eq_true _ _ |>.mp h5 with h5 | h5 <;> simp only [Bool.and_eq_true, beq_iff_eq] at h5
  · rw [h5.1] at hc'
    rw [h5.2] at hpc'
    have hl := of_decide_eq_true (hnext.symm.trans hc'.1)
    refine .inl ⟨hpc', ⟨⟨hl, (hk _ (by simp)).trans h.rsp, (hm'.regs _ _ h1).trans hleft, (hk _ (by simp)).trans h.rcx,
      (hk _ (by simp)).trans h.rdx, (hk _ (by simp)).trans h.rsi, ?_, hkeep,
      hm'.df.trans h.df, by rw [hd]; exact h.mem⟩,
      (hk _ (by simp)).trans h.e, fun r hr ↦ ?_, fun _ ↦ (hk _ (by simp)).trans h.r15⟩⟩
    · rw [show reg st'.data L.c = _ from hm'.regs _ _ h2, ev_add]
      show reg st.data L.c + BitVec.ofNat 64 1 = _
      rw [h.c, ← BitVec.ofNat_add]
    · rw [hr] at h3
      simp only [beq_iff_eq] at h3
      exact (hm'.regs _ _ h3).trans (h.tmp (by rw [hr]; rfl))
  · rw [h5.1] at hc'
    rw [h5.2] at hpc'
    have hl := of_decide_eq_false (hnext.symm.trans hc'.1)
    refine .inr ⟨hpc', (hk _ (by simp)).trans h.rsp, (hk _ (by simp)).trans h.r15, hkeep, hm'.df.trans h.df, ?_⟩
    rw [hd, show x.R = i + 1 by omega]
    exact h.mem

/-- **The streamed drain**, from row `i`'s head to the exit. -/
theorem rows_loop : ∀ (n i : Nat) (st : MachineState), x.R - i ≤ n → Row L x i st.data →
    st.pc = Host.addrOf (k + L.head) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.exit) ∧ Fin L x st'.data) st
  | 0, i, _, hn, h, _ => absurd h.lt (by omega)
  | n + 1, i, _, hn, h, hpc => (row_head hp C hx h hpc).bind fun st1 h1 ↦
    (lines_loop hp C hx x.K 0 st1 (by omega) h1.2 h1.1).bind fun st2 h2 ↦
      (row_tail hp C hx h2.2 h2.1).bind fun st' h' ↦
        h'.elim (fun h' ↦ rows_loop n (i + 1) st' (by omega) h'.2 h'.1) fun h' ↦ .done _ h'

/-- **A streamed drain's loops** from the first row's head to the exit, every line copied. -/
theorem stream_loop {st : MachineState} (h : Row L x 0 st.data) (hpc : st.pc = Host.addrOf (k + L.head)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.exit) ∧ Fin L x st'.data) st :=
  rows_loop hp C hx x.R 0 st (Nat.sub_le _ _) h hpc

end

end

end ProverX64V3Clmul.Ntt.Gathered
