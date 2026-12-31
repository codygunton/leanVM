module

public import ProverGlibc.Frame
public import ProverGlibc.Text.Memmove
public import NativeRustcX64.Mem.Common
import ProverAsm.Heavy

/-!
# What the paths of glibc's `memmove` share

- `Entry m`: what the proofs ask of the entry state `m`: `MemmovePre` with no scratch stack, the destination above the lowest 128 bytes when it is not empty, and the four tuning words
  mapped, with the bounds that glibc itself sets (`Words`).
- `Track m m'`: what holds from the first instruction on: RAX is the destination, RSP and the callee-saved registers are the entry's.
- `Post m st`: the function has returned with `MemmovePost`.
- `finish`: a return, with all copied.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

@[expose] public section

/-- The branch targets of the text. -/
def jt : List (Nat × Nat) := jumpTable code

/-- The copy that a call from `m` asks for. -/
def F (m : MachineData) : Frame := ⟨m.dmem, reg m .rdi, reg m .rsi, (reg m .rdx).toNat⟩

/-- The function has returned. -/
def Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ reg st.data .rax = reg m .rdi ∧ BytesAt st.data.dmem (reg m .rdi) (bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) ∧
    SameOutside m.dmem st.data.dmem (InRange (reg m .rdi) (reg m .rdx).toNat) ∧ Saved m st.data ∧ st.data.df = m.df

/-- What holds from the first instruction on. -/
structure Track (m m' : MachineData) : Prop where
  rax : m'.regs.get64 .rax = reg m .rdi
  rsp : m'.regs.get64 .rsp = rspOf m
  saved : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r
  df : m'.df = m.df

/-- A symbolic state that keeps these registers. -/
def keepsT (S : SState) : Bool :=
  allRegs.all fun r ↦ !(calleeSaved r || r == .rax || r == .rsp) || S.reg r == some (.reg r)

section
variable [Kraken.Labels]

/-- A tuning word: mapped, and its value. -/
structure Word (m : MachineData) (l : Label) (n v : Nat) : Prop where
  mapped : Mapped m.dmem (Kraken.Labels.label! l).toBitVec n
  noWrap : NoWrap (Kraken.Labels.label! l).toBitVec n
  val : Mem.loadInt m.dmem (Kraken.Labels.label! l).toBitVec n = some (v : Int)

/-- The entry state. -/
structure Entry (m : MachineData) : Prop where
  stk : StackOk m 0
  ok : (F m).Ok
  apart : Apart (reg m .rdi) (reg m .rdx).toNat (rspOf m) 8
  /-- The destination is above the lowest 128 bytes, which no program has mapped. -/
  low : (reg m .rdx).toNat ≠ 0 → 128 ≤ (reg m .rdi).toNat
  df : m.df = false
  /-- glibc's bounds of `x86_non_temporal_threshold`. -/
  nt : ∃ v, 0x4040 ≤ v ∧ v < 2 ^ 60 ∧ Word m "__x86_shared_non_temporal_threshold" 8 v
  /-- glibc's lower bound of `x86_rep_movsb_threshold` with vectors of 32 bytes. -/
  movsb : ∃ v, 256 ≤ v ∧ v < 2 ^ 64 ∧ Word m "__x86_rep_movsb_threshold" 8 v
  stop : ∃ v < 2 ^ 64, Word m "__x86_rep_movsb_stop_threshold" 8 v
  control : ∃ v < 2 ^ 32, Word m "__x86_string_control" 4 v

end

end

public section

variable {m : MachineData}

theorem Track.sameRegs {m1 m2 : MachineData} (h : Track m m1) (hs : SameRegs m1 m2) : Track m m2 := by
  obtain ⟨h1, -, h3⟩ := hs
  exact ⟨by rw [h1]; exact h.rax, by rw [h1]; exact h.rsp, fun r hr ↦ by rw [h1]; exact h.saved r hr, h3.trans h.df⟩

theorem Track.walk [Kraken.Labels] {env : Env} {S : SState} {m1 m2 : MachineData} (h : Track m m1) (hr : env.regs = m1.regs.get64) (hm : Match env S m2) (hk : keepsT S = true)
    (hdf : m2.df = m1.df) : Track m m2 := by
  have hk' : ∀ r, (calleeSaved r || r == .rax || r == .rsp) = true → m2.regs.get64 r = m1.regs.get64 r := fun r hr' ↦ by
    have := List.all_eq_true.mp hk r (mem_allRegs r)
    rw [hr'] at this
    have := hm.regs r _ (by simpa using this)
    rw [this, ← hr]
    rfl
  exact ⟨(hk' _ rfl).trans h.rax, (hk' _ rfl).trans h.rsp, fun r hr' ↦ (hk' r (by rw [hr']; rfl)).trans (h.saved r hr'), hdf.trans h.df⟩

/-- The return block, with `vzeroupper` or without. -/
theorem ret_all [Host] {k i : Nat} {ds : List Directive} (hp : Placed code k) (hds : (code.drop i).take ds.length = ds) (hne : ds ≠ []) {S' : SState}
    (hx : exec ds sRet = some (S', .ret (.load 0 0 8))) (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hrax : S'.reg .rax = some (.reg .rax)) (hmem : S'.mem = [])
    (hkeeps : keeps sRet S' = true) (he : Entry m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (ht : Track m st.data) {V : OHeld} {C : Int → Prop}
    (hI : OInv (F m) V C st.data) (hC : ∀ j : Int, 0 ≤ j → j < (reg m .rdx).toNat → C j) : Eventually (step1 Host.exe) (Post m) st := by
  have hin : ds.IsInfixAt Host.prog (k + i) := by
    have : ds.IsInfixAt code i := by rw [← hds]; exact List.take_prefix _ _
    exact this.trans hp.1 hne
  have hD := he.ok.wrapD
  have hap := he.apart
  have hstk := he.stk
  have hsame : SameOutside m.dmem st.data.dmem (InRange (reg m .rdi) (reg m .rdx).toNat) := fun p hp ↦ hI.inv.same p fun ⟨j, hj, e⟩ ↦ hp (by
    have hb := hI.bound j hj
    have h1 := toNat_ofInt_add (A := (F m).D) he.ok.wrapD hb.1 hb.2
    unfold InRange
    rw [e]
    change (((F m).D + BitVec.ofInt 64 j - (F m).D).toNat) < (F m).n
    rw [toNat_sub_of_le _ _ (by omega)]
    omega)
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ hsame _ (by
    change (reg m .rdi).toNat + (reg m .rdx).toNat ≤ 2 ^ 64 at hD
    unfold Apart at hap
    rw [inRange_iff hD, toNat_add_ofNat _ _ (by have := hstk.2.1; omega)]
    omega)
  have hmap : Mapped st.data.dmem (rspOf m) 8 := fun i hi ↦ by
    rw [hslot i hi]
    have := hstk.2.2 i (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 0 = rspOf m from BitVec.sub_zero _] at this
  let env := Env.ofMachine st.data [(rspOf m, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hstk.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sRet st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨show st.data.regs.get64 .rsp = (Sym.ptr 0 0).eval env by simp [Sym.eval, env, ht.rsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 0) (n := 8) rfl (by decide) (by decide)
  refine exec_at hin hx hwf (fun _ h => nomatch h) hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' := hm'.dmem_eq hwf hmem
  have hs' := Match.saved hm hm' hwf rfl hkeeps
  refine ⟨?_, ?_, (Match.reg_eq hm hm' rfl hrax).trans ht.rax, ?_, ?_, ⟨fun r hr ↦ (hs'.1 r hr).trans (ht.saved r hr), ?_⟩, hm'.df.trans ht.df⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 0 = rspOf m := by simp [env]
    rw [hb] at hread
    rw [loadInt_congr hslot] at hread
    exact (retOf_of_loadInt hread).symm
  · have h := hm'.regs .rsp _ hrsp
    simp only [Sym.eval, env, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h
    exact h
  · intro i hi
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hd']
    have := hI.inv.done (reg m .rdi + BitVec.ofNat 64 i) ⟨i, hC i (by omega) (by omega), by rw [BitVec.ofInt_natCast]; rfl⟩
    refine this.trans ?_
    congr 3
    show reg m .rdi + _ + (reg m .rsi - reg m .rdi) = _
    bv_omega
  · intro p hp
    rw [hd']
    exact hsame p hp
  · intro p hp
    rw [hd']
    exact hI.inv.kept p hp

/-- `vzeroupper; ret`. -/
@[expose] def vzRet : List Directive := (code.drop 11).take 2

/-- The symbolic state after it. -/
@[expose] def sEnd : SState := init [8] [(.rsp, .ptr 0 8)]

/-- **The return after `vzeroupper`**, with all copied. -/
theorem finish [Host] {k i : Nat} (hp : Placed code k) (hi : (code.drop i).take 2 = vzRet) (he : Entry m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (ht : Track m st.data)
    {V : OHeld} {C : Int → Prop} (hI : OInv (F m) V C st.data) (hC : ∀ j : Int, 0 ≤ j → j < (F m).n → C j) : Eventually (step1 Host.exe) (Post m) st :=
  ret_all (ds := vzRet) (S' := sEnd) hp hi (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide) he hpc ht hI hC

/-! ## Walks -/

section
variable [Host] {k : Nat} {cuts : List Nat}

/-- **A walk that reads no memory**, with what it keeps. -/
theorem walk0 (hp : Placed code k) {i : Nat} {lv : List Leaf} (hw : run code jt cuts i gprInit = some lv) (hq : lv.all (fun lf ↦ quiet lf.S) = true) {st : MachineState}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (Env.ofMachine st.data []) k) lv) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (Env.ofMachine st.data []) k st' → Quiet st.data st'.data → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  gpr_then hp hw hq (Env.wf_nil _).toWFRo hret hpc (match_nil _) rfl rfl rfl rfl cont

/-- The environment of a walk that reads the word `l` of `n` bytes. -/
@[expose] def wordEnv (m : MachineData) (l : Label) (n : Nat) : Env := { Env.ofMachine m [((Kraken.Labels.label! l).toBitVec, n)] with roRegions := [0] }

/-- **A walk that reads one tuning word.** -/
theorem walk1 (hp : Placed code k) {i n v : Nat} {l : Label} {lv : List Leaf} (hw : run code jt cuts i (gprInit [n] [(l, 0)]) = some lv) (hq : lv.all (fun lf ↦ quiet lf.S) = true)
    {st : MachineState} (hword : Word st.data l n v) (hret : AllOf (fun lf ↦ lf.stop.RetOk (wordEnv st.data l n) k) lv) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (wordEnv st.data l n) k st' → Quiet st.data st'.data → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hwf : (wordEnv st.data l n).WFRo :=
    { noWrap := fun r b n' h ↦ by
        match r, h with
        | 0, h => cases h; exact hword.noWrap
      mapped := fun r b n' h ↦ by
        match r, h with
        | 0, h => cases h; exact hword.mapped
      disjointOf := fun r r' b b' n1 n2 hr _ h _ ↦ by
        match r, h with
        | 0, h => exact absurd (List.mem_singleton.mpr rfl) hr }
  exact gpr_then hp hw hq hwf hret hpc
    (match_ofMachine_ro (m := st.data) (regions := [((Kraken.Labels.label! l).toBitVec, n)]) (vars := fun _ ↦ 0) (ret := 0) (ro := [0]) (sregions := [n]) (known := [])
      (labels := [(l, 0)]) (bounds := []) (aliases := []) ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial) rfl rfl rfl rfl cont

/-- The word's value, as a walk reads it. -/
theorem word_eval {m : MachineData} {l : Label} {n v : Nat} (h : Word m l n v) : (Sym.load 0 0 n).eval (wordEnv m l n) = BitVec.ofNat 64 v := by
  let f := fun i ↦ (m.dmem.get? ((Kraken.Labels.label! l).toBitVec + BitVec.ofNat 64 i)).getD 0
  have h1 := loadInt_of_get? m.dmem (Kraken.Labels.label! l).toBitVec n f fun i hi ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.mapped i hi)
    show _ = some ((m.dmem.get? _).getD 0)
    rw [hb]; rfl
  rw [h.val] at h1
  show BitVec.ofInt 64 (Int.ofBytes ((List.range n).map fun i ↦ (m.dmem.get? ((Kraken.Labels.label! l).toBitVec + BitVec.ofNat 64 (0 + i))).getD 0)) = _
  simp only [Nat.zero_add]
  rw [← Option.some.inj h1]
  exact BitVec.ofInt_natCast ..

/-- `ja` after a comparison. -/
theorem ja_eval {env : Env} (a b : Sym) :
    ((SBool.cmp .ult .W64 a b).not.and (SBool.cmp .eq .W64 a b).not).eval env = decide ((b.eval env).toNat < (a.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq, BitVec.toNat_eq]
  omega

/-- `jbe` after a comparison. -/
theorem jbe_eval {env : Env} (a b : Sym) : ((SBool.cmp .ult .W64 a b).or (SBool.cmp .eq .W64 a b)).eval env = decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_eq]
  omega

/-- `jb` after a comparison. -/
theorem jb_eval {env : Env} (a b : Sym) : (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

theorem Word.of_dmem {m m' : MachineData} {l : Label} {n v : Nat} (h : Word m l n v) (hd : m'.dmem = m.dmem) : Word m' l n v :=
  ⟨hd ▸ h.mapped, h.noWrap, hd ▸ h.val⟩

/-! ## The head: at least 32 bytes, the first 32 loaded -/

/-- The roles of the argument registers. -/
@[expose] def ρ0 (m : MachineData) : Roles := [(.rdi, .dst 0), (.rsi, .src 0), (.rdx, .num (F m).n)]

/-- `ymm0` holds the first 32 bytes. -/
@[expose] def V0 : OHeld := fun r ↦ if r = .mm0 then some (0, 32) else none

/-- **The head's state** at the directive `i`: the arguments as at the entry, the first 32 source bytes in `ymm0`, nothing copied. -/
structure Big (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  tr : Track m st.data
  roles : (ρ0 m).Ok (F m) st.data.regs.get64
  inv : OInv (F m) V0 (fun _ ↦ False) st.data
  dmem : st.data.dmem = m.dmem
  n32 : 32 ≤ (F m).n

theorem Big.rdx {i : Nat} {st : MachineState} (h : Big m k i st) : (st.data.regs.get64 .rdx).toNat = (F m).n := by
  rw [h.roles.2.2.1]
  show (BitVec.ofInt 64 ((F m).n : Int)).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (reg m .rdx).isLt

/-- Symbolic registers that keep the arguments. -/
@[expose] def keepsArgs (S : SState) : Bool := keepsT S && (S.reg .rdi == some (.reg .rdi) && (S.reg .rsi == some (.reg .rsi) && S.reg .rdx == some (.reg .rdx)))

/-- A walk that keeps the arguments, from a head state to a head state. -/
theorem Big.walk {i i' : Nat} {st st' : MachineState} (h : Big m k i st) {env : Env} {S : SState} (hr : env.regs = st.data.regs.get64) (hm : Match env S st'.data)
    (hq : Quiet st.data st'.data) (hk : keepsArgs S = true) (hpc : st'.pc = Host.addrOf (k + i')) : Big m k i' st' := by
  simp only [keepsArgs, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨hk, h1, h2, h3⟩ := hk
  refine ⟨hpc, h.tr.walk hr hm hk hq.df, ⟨?_, ?_, ?_, trivial⟩, h.inv.quiet hq, hq.dmem.trans h.dmem, h.n32⟩
  · exact (hm.regs _ _ h1).trans ((congrFun hr .rdi).trans h.roles.1)
  · exact (hm.regs _ _ h2).trans ((congrFun hr .rsi).trans h.roles.2.1)
  · exact (hm.regs _ _ h3).trans ((congrFun hr .rdx).trans h.roles.2.2.1)

end

end

end ProverGlibc.Memmove
