module

public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.Str.TrimParallelWalks
public import ProverAsm.Runtime.X64.Topology.Str.TrimKit
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Str.TrimParallelWalks

/-!
# The copy of `str::trim_matches` in `parallel` meets its contract

`Str/Trim.lean` with RBP and R14 exchanged: the two copies of the code differ in the second register they save.

The proof

It calls nothing and writes only its two pushes (`Mid`: the state after them). What is proved: it reads only the
string and its table, it ends, and what it returns is a part of the string between two characters. Of the characters it
drops, only this is proved: none is an ASCII one that is not white, and the part does not end in a line feed
(`Trimmed`). That is what a line's reader needs (`trimLine`).

The string is `cs`; a place in it is a split of `cs`. The loop over the first characters is at `A`, the characters
already dropped (`from22`, `from65`). Then `M`, at most the first kept character, is fixed, and the loop over the last
characters drops from the end of `R` (`from123`, `from120`, `from166`). `from197` returns a middle part.
-/

namespace ProverAsm.Runtime.Topo.TrimPar

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.Trim
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Std.TrimMatchesIsWhitespace (code jumpTargets)

@[expose] public section

/-- The registers the loops do not write. -/
def rgs : List Reg64 := [.rax, .r14, .r12, .r13, .r15]

/-- RSP after the pushes. -/
abbrev fr (m0 : MachineData) : BitVec 64 := rspOf m0 - 16#64

/-- The table's address. -/
abbrev mapA [Kraken.Labels] : BitVec 64 := (Kraken.label! whiteMap).toBitVec

/-- The address `i` bytes into the string. -/
abbrev adr (m0 : MachineData) (i : Nat) : BitVec 64 := reg m0 .rdi + BitVec.ofNat 64 i

/-- **The state `m1` after the pushes**, for the string `cs`. -/
structure Mid [Kraken.Labels] (m0 : MachineData) (cs : List Char) (m1 : MachineData) : Prop where
  frm : Mapped m1.dmem (fr m0) 24 ∧ NoWrap (fr m0) 24
  tab : Mapped m1.dmem mapA 256 ∧ NoWrap mapA 256
  src : Mapped m1.dmem (reg m0 .rdi) (len cs) ∧ NoWrap (reg m0 .rdi) (len cs)
  txt : BytesAt m1.dmem (reg m0 .rdi) (enc cs)
  lt : len cs < 2 ^ 64
  rbx : WordAt m1.dmem (fr m0 + BitVec.ofNat 64 0) 8 (reg m0 .rbx).toNat
  rbp : WordAt m1.dmem (fr m0 + BitVec.ofNat 64 8) 8 (reg m0 .rbp).toNat
  ret : WordAt m1.dmem (fr m0 + BitVec.ofNat 64 16) 8 (retOf m0).toBitVec.toNat
  rax : reg m1 .rax = reg m0 .rdi

/-- What the loops keep. -/
abbrev St (m0 m1 m : MachineData) : Prop := Same (fr m0) rgs m1.dmem m1 m

/-- The return: the part `N` of the string. -/
def Goal (m0 m1 : MachineData) (cs : List Char) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ st.data.dmem = m1.dmem ∧ st.data.df = m1.df ∧
    (reg st.data .rbx = reg m0 .rbx ∧ reg st.data .rbp = reg m0 .rbp ∧ ∀ r ∈ [Reg64.r14, .r12, .r13, .r15],
      reg st.data r = reg m1 r) ∧
    ∃ A N Z, cs = A ++ (N ++ Z) ∧ Trimmed A N Z ∧ reg st.data .rax = adr m0 (len A) ∧
      reg st.data .rdx = BitVec.ofNat 64 (len N)

/-- The regions of a walk without a character. -/
def rg [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) := [(fr m0, 24), (mapA, 256)]

/-- The regions of a walk that reads the `w` bytes of the character at `a`. -/
def rgC [Kraken.Labels] (m0 : MachineData) (a : BitVec 64) (w : Nat) : List (BitVec 64 × Nat) :=
  [(fr m0, 24), (mapA, 256), (a, w)]

/-- At `22`, `A` dropped. -/
structure At22 [Kraken.Labels] (m0 m1 : MachineData) (cs A : List Char) (m : MachineData) : Prop where
  st : St m0 m1 m
  r8 : reg m .r8 = mapA
  rdx : reg m .rdx = BitVec.ofNat 64 (len A)
  rsi : reg m .rsi = adr m0 (len A)
  rdi : reg m .rdi = adr m0 (len cs)

/-- At `65`, past the character `c` of `w` bytes after `A`. -/
structure At65 [Kraken.Labels] (m0 m1 : MachineData) (cs A : List Char) (c : Char) (w : Nat) (m : MachineData) :
    Prop where
  st : St m0 m1 m
  r8 : reg m .r8 = mapA
  rcx : reg m .rcx = BitVec.ofNat 64 (len A)
  r9 : ∀ b, String.utf8EncodeChar c = [b] → reg m .r9 = BitVec.ofNat 64 b.toNat
  r10 : reg m .r10 = adr m0 (len A)
  rsi : reg m .rsi = adr m0 (len A + w)
  rdi : reg m .rdi = adr m0 (len cs)

/-- In the loop over the last characters: `A` dropped, `M` kept, RDI at the end of `R`. -/
structure Tail (m0 m1 : MachineData) (A M R : List Char) (m : MachineData) : Prop where
  st : St m0 m1 m
  rcx : reg m .rcx = BitVec.ofNat 64 (len A)
  rdx : reg m .rdx = BitVec.ofNat 64 (len (A ++ M))
  rsi : reg m .rsi = adr m0 (len (A ++ M))
  rdi : reg m .rdi = adr m0 (len (A ++ M ++ R))

/-- The leaves of `65`. -/
def out65 (lf : Leaf) : Bool :=
  atOne [19, 107] lf.stop && keeps rgs lf.S && lf.S.reg .r8 == some (.label whiteMap) &&
    lf.S.reg .rcx == some (.reg .rcx) &&
    lf.S.reg .rsi == some (.reg .rsi) && lf.S.reg .rdi == some (.reg .rdi) &&
    lf.S.reg .rdx == some (.bin .add .W64 (.reg .rcx) (.bin .sub .W64 (.reg .rsi) (.reg .r10))) &&
    if atOne [19] lf.stop then white .r9 lf.conds else lf.conds.contains (cNine .r9, false)

/-- The leaves of `166`. -/
def out166 (lf : Leaf) : Bool :=
  atOne [120, 194] lf.stop && keeps rgs lf.S && lf.S.reg .r8 == some (.label whiteMap) &&
    lf.S.reg .rcx == some (.reg .rcx) && lf.S.reg .rdx == some (.reg .rdx) && lf.S.reg .rsi == some (.reg .rsi) &&
    lf.S.reg .rdi == some (.reg .rdi) && lf.S.reg .r9 == some (.reg .r9) &&
    (atOne [194] lf.stop || white .r10 lf.conds)

/-- The leaves of `22` that read a character of `w` bytes. -/
def to65 (w : Nat) (S : SState) : Bool :=
  keeps rgs S && S.reg .r8 == some (.reg .r8) && S.reg .rcx == some (.reg .rdx) && S.reg .r10 == some (.ptr 2 0) &&
    S.reg .rsi == some (.ptr 2 w) && S.reg .rdi == some (.reg .rdi) &&
    (w != 1 || S.reg .r9 == some (.un (.zext .W8) .W32 (.load 2 0 1)))

/-- The leaves of `123` that read a character of `w` bytes. -/
def to166 (w : Nat) (S : SState) : Bool :=
  keeps rgs S && S.reg .r8 == some (.reg .r8) && S.reg .rcx == some (.reg .rcx) && S.reg .rdx == some (.reg .rdx) &&
    S.reg .rsi == some (.reg .rsi) && S.reg .r9 == some (.ptr 2 w) && S.reg .rdi == some (.ptr 2 0) &&
    (w != 1 || S.reg .r10 == some (.un (.sext .W8) .W32 (.load 2 0 1)))

end

public section

section
variable [Host] {m0 m1 : MachineData} {cs : List Char} {k : Nat}

theorem rg_ok (hM : Mid m0 cs m1) {m : MachineData} (h : St m0 m1 m) :
    ∀ r ∈ rg m0, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  rw [h.mem]
  intro r hr
  simp only [rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hM.frm
  · exact hM.tab

/-- The character `c` after `A`: its bytes are in the string. -/
theorem rgC_ok (hM : Mid m0 cs m1) {m : MachineData} (h : St m0 m1 m) {A Z : List Char} {c : Char}
    (hc : cs = A ++ ([c] ++ Z)) {w : Nat} (hw : len [c] = w) :
    ∀ r ∈ rgC m0 (adr m0 (len A)) w, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
  intro r hr
  rw [show rgC m0 (adr m0 (len A)) w = rg m0 ++ [(adr m0 (len A), w)] from rfl, List.mem_append,
    List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact rg_ok hM h r hr
  · have h1 : len A + w ≤ len cs := by rw [hc, len_append, len_append, hw]; omega
    have h2 : 0 < w := hw ▸ len_single_pos c
    rw [h.mem]
    exact ⟨hM.src.1.shift h1, hM.src.2.shift h1 h2⟩

/-- **A walk's state without a character.** -/
theorem cut_match {m : MachineData} (h : St m0 m1 m) {bds : List (Sym × Nat)} {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (roEnv m (rg m0))) regs)
    (hb : AllOf (fun p ↦ (p.1.eval (roEnv m (rg m0))).toNat < p.2) bds) :
    Match (roEnv m (rg m0)) (cut bds regs) m :=
  ro_match rfl ⟨h.rsp0, hr⟩ ⟨rfl, trivial⟩ hb trivial fun _ h ↦ nomatch h

/-- **A walk's state with a character.** -/
theorem cutC_match {m : MachineData} (h : St m0 m1 m) {a : BitVec 64} {w : Nat} {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (roEnv m (rgC m0 a w))) regs) :
    Match (roEnv m (rgC m0 a w)) (cutC w regs) m :=
  ro_match rfl ⟨h.rsp0, hr⟩ ⟨rfl, trivial⟩ trivial trivial fun _ h ↦ nomatch h

/-- The index into the table. -/
theorem low8_lt (env : Env) (r : Reg64) : ((Sym.un (.zext .W8) .W32 (.reg r)).eval env).toNat < 256 := by
  show ((((env.regs r).setWidth 8).setWidth 32).setWidth 64).toNat < 256
  have := ((env.regs r).setWidth 8).isLt
  simp only [BitVec.toNat_setWidth] at this ⊢
  omega

/-- A byte of the character, as a walk loads it. -/
theorem byte_load (hM : Mid m0 cs m1) {m : MachineData} (h : St m0 m1 m) {A Z : List Char} {c : Char}
    (hc : cs = A ++ ([c] ++ Z)) {w j : Nat} {b : UInt8} (hb : (String.utf8EncodeChar c)[j]? = some b) :
    (roEnv m (rgC m0 (adr m0 (len A)) w)).load 2 j 1 = BitVec.ofNat 64 b.toNat := by
  rw [load1]
  show BitVec.ofNat 64 ((m.dmem.get? (adr m0 (len A) + BitVec.ofNat 64 j)).getD 0).toNat = _
  rw [h.mem, char_at hM.txt hc hb]
  rfl

/-! ## The return -/

/-- **From `197`**: the part from RCX to RDX. -/
theorem from197 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {st : MachineState} (h : St m0 m1 st.data)
    (hpc : st.pc = Host.addrOf (k + 197)) {A N Z : List Char} (hc : cs = A ++ (N ++ Z)) (ht : Trimmed A N Z)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (len A)) (hdx : reg st.data .rdx = BitVec.ofNat 64 (len (A ++ N))) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk hp w197 (rg_ok hM h) (cut_match h trivial trivial) hpc (by decide +kernel)
    ⟨fun st' hm _ hs hd ↦ ?_, trivial⟩
  have w0 := hM.rbx
  have w8 := hM.rbp
  have w16 := hM.ret
  rw [← h.mem] at w0 w8 w16
  refine .done _ ⟨ret_pc w16 hs, ?_, hd.trans h.mem, hm.df.trans h.df, ⟨?_, ?_, fun r hr ↦ ?_⟩, A, N, Z, hc, ht, ?_,
    ?_⟩
  · refine (regV hm .rsp (.ptr 0 24)).trans ?_
    show rspOf m0 - 16#64 + 24#64 = _
    bv_omega
  · exact (regV hm .rbx (.load 0 0 8)).trans ((load_word rfl w0).trans (ofNat_self _))
  · exact (regV hm .rbp (.load 0 8 8)).trans ((load_word rfl w8).trans (ofNat_self _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (regK hm .r14).trans (h.regs .r14 (by simp [rgs]))
    · exact (regK hm .r12).trans (h.regs .r12 (by simp [rgs]))
    · exact (regK hm .r13).trans (h.regs .r13 (by simp [rgs]))
    · exact (regK hm .r15).trans (h.regs .r15 (by simp [rgs]))
  · refine (regV hm .rax (.bin .add .W64 (.reg .rcx) (.reg .rax))).trans (add64.trans ?_)
    show reg st.data .rcx + reg st.data .rax = _
    rw [hcx, h.regs .rax (by simp [rgs]), hM.rax, BitVec.add_comm]
  · refine (regV hm .rdx (.bin .sub .W64 (.reg .rdx) (.reg .rcx))).trans (sub64.trans ?_)
    show reg st.data .rdx - reg st.data .rcx = _
    rw [hcx, hdx, len_append, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

/-! ## The loop over the last characters -/

/-- **From `194`**: the last character is kept. -/
theorem from194 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {st : MachineState} (h : St m0 m1 st.data)
    (hpc : st.pc = Host.addrOf (k + 194)) {A M R Z : List Char} (hc : cs = A ++ ((M ++ R) ++ Z))
    (ht : Trimmed A (M ++ R) Z)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (len A)) (hdx : reg st.data .rdx = BitVec.ofNat 64 (len (A ++ M)))
    (hsi : reg st.data .rsi = adr m0 (len (A ++ M))) (h9 : reg st.data .r9 = adr m0 (len (A ++ (M ++ R)))) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk hp w194 (rg_ok hM h) (cut_match h trivial trivial) hpc (by decide +kernel)
    ⟨fun st' hm _ hs hd ↦ ?_, trivial⟩
  refine from197 hp hM (h.step hm hd) hs hc ht ((regK hm .rcx).trans hcx) ?_
  refine (regV hm .rdx (.bin .add .W64 (.reg .r9) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))).trans (add64.trans ?_)
  rw [sub64]
  show reg st.data .r9 + (reg st.data .rdx - reg st.data .rsi) = _
  rw [h9, hdx, hsi]
  show reg m0 .rdi + _ + (_ - (reg m0 .rdi + _)) = _
  generalize BitVec.ofNat 64 (len (A ++ (M ++ R))) = x
  generalize BitVec.ofNat 64 (len (A ++ M)) = y
  generalize reg m0 .rdi = p
  bv_omega

/-- **From `120`**: at the end of `R`, or its last character is next (`ih`). -/
theorem from120 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {A M R Z : List Char} (hc : cs = A ++ (M ++ (R ++ Z)))
    (ht : Trimmed A M Z)
    (ih : ∀ R' c, R = R' ++ [c] → ∀ st : MachineState, Tail m0 m1 A M R st.data → reg st.data .r8 = mapA →
      st.pc = Host.addrOf (k + 123) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st)
    {st : MachineState} (h : Tail m0 m1 A M R st.data) (h8 : reg st.data .r8 = mapA)
    (hpc : st.pc = Host.addrOf (k + 120)) : Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk hp w120 (rg_ok hM h.st) (cut_match h.st trivial trivial) hpc (by decide +kernel)
    ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
  · have he : reg st.data .rsi = reg st.data .rdi := of_eq hcd.1
    rw [h.rsi, h.rdi] at he
    have hl : len (A ++ M ++ R) < 2 ^ 64 := by
      have := hM.lt
      rw [hc, ← List.append_assoc, ← List.append_assoc, len_append] at this
      omega
    obtain rfl := no_rest hl he
    exact from197 hp hM (h.st.step hm hd) hs hc ht ((regK hm .rcx).trans h.rcx)
      ((regK hm .rdx).trans h.rdx)
  · have hne : reg st.data .rsi ≠ reg st.data .rdi := of_ne hcd.1
    rcases List.eq_nil_or_concat R with hR | ⟨R', c, hR⟩
    · refine absurd ?_ hne
      rw [h.rsi, h.rdi, hR, List.append_nil]
    · rw [List.concat_eq_append] at hR
      exact ih R' c hR st' ⟨h.st.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx,
        (regK hm .rsi).trans h.rsi, (regK hm .rdi).trans h.rdi⟩ ((regK hm .r8).trans h8) hs

/-- **From `166`**: the last character, before RDI, is dropped or kept. -/
theorem from166 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {A M R Z : List Char} {c : Char}
    (hc : cs = A ++ (M ++ (R ++ ([c] ++ Z)))) (ht : Trimmed A M Z) (hlf : ¬ LfC c)
    (h120 : ¬ InkC c → ∀ st : MachineState, Tail m0 m1 A M R st.data → reg st.data .r8 = mapA →
      st.pc = Host.addrOf (k + 120) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st)
    {st : MachineState} (h : Tail m0 m1 A M R st.data) (h8 : reg st.data .r8 = mapA)
    (h9 : reg st.data .r9 = adr m0 (len (A ++ M ++ (R ++ [c]))))
    (hv : ∀ b, String.utf8EncodeChar c = [b] → reg st.data .r10 = BitVec.ofNat 64 b.toNat)
    (hpc : st.pc = Host.addrOf (k + 166)) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk_all out166 hp w166 (rg_ok hM h.st) (cut_match h.st ⟨h8, trivial⟩ ⟨low8_lt _ _, trivial⟩) hpc
    (by decide +kernel) (by decide +kernel) fun lf hlf st' hm hcd hs hd ↦ ?_
  simp only [out166, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h10⟩, h11⟩ := hlf
  have hT : Tail m0 m1 A M R st'.data := ⟨h.st.step hm hd h2, (hm.regs .rcx _ h4).trans h.rcx,
    (hm.regs .rdx _ h5).trans h.rdx, (hm.regs .rsi _ h6).trans h.rsi, (hm.regs .rdi _ h7).trans h.rdi⟩
  obtain ⟨i, hi, he⟩ := atOne_iff h1
  rw [he] at hs h11
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact h120 (white_ink hv hcd (by simpa [atOne] using h11)) st' hT (hm.regs .r8 _ h3) hs
  · refine from194 hp hM hT.st hs (M := M) (R := R ++ [c]) (Z := Z) ?_ ?_ hT.rcx hT.rdx hT.rsi ?_
    · rw [hc]
      simp only [List.append_assoc]
    · rw [← List.append_assoc]
      exact ht.keep hlf
    · refine (hm.regs .r9 _ h10).trans (h9.trans ?_)
      rw [List.append_assoc]

/-- A leaf of `123` that read the character. -/
theorem leaf123 {A M R : List Char} {c : Char} {st st' : MachineState} (h : Tail m0 m1 A M (R ++ [c]) st.data)
    (h8 : reg st.data .r8 = mapA) {w : Nat} (hw : len [c] = w) {S : SState}
    (hm : Match (roEnv st.data (rgC m0 (adr m0 (len (A ++ M ++ R))) w)) S st'.data)
    (hd : st'.data.dmem = st.data.dmem) (hk : to166 w S = true) :
    Tail m0 m1 A M R st'.data ∧ reg st'.data .r8 = mapA ∧ reg st'.data .r9 = adr m0 (len (A ++ M ++ (R ++ [c]))) ∧
      (w = 1 → reg st'.data .r10 = (sb 0).eval (roEnv st.data (rgC m0 (adr m0 (len (A ++ M ++ R))) w))) := by
  simp only [to166, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h10⟩ := hk
  refine ⟨⟨h.st.step hm hd h1, (hm.regs .rcx _ h3).trans h.rcx, (hm.regs .rdx _ h4).trans h.rdx,
    (hm.regs .rsi _ h5).trans h.rsi, (hm.regs .rdi _ h7).trans (BitVec.add_zero _)⟩, (hm.regs .r8 _ h2).trans h8,
    (hm.regs .r9 _ h6).trans ?_, fun h1 ↦ hm.regs .r10 _ (by simpa [h1] using h10)⟩
  show adr m0 (len (A ++ M ++ R)) + BitVec.ofInt 64 (w : Int) = _
  rw [BitVec.ofInt_natCast, addr_add, ← List.append_assoc (A ++ M), len_append (A ++ M ++ R), hw]

/-- One character of the loop over the last characters. -/
theorem step123 {A M R Z : List Char} {c : Char} (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1)
    (ht : Trimmed A M Z)
    (ih : ¬ InkC c → ∀ R' c', R = R' ++ [c'] → ∀ st : MachineState, Tail m0 m1 A M R st.data → reg st.data .r8 = mapA →
      st.pc = Host.addrOf (k + 123) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st)
    (hc : cs = A ++ (M ++ (R ++ ([c] ++ Z)))) (st : MachineState) (h : Tail m0 m1 A M (R ++ [c]) st.data)
    (h8 : reg st.data .r8 = mapA) (hpc : st.pc = Host.addrOf (k + 123)) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  have hc' : cs = (A ++ M ++ R) ++ ([c] ++ Z) := by rw [hc]; simp only [List.append_assoc]
  have a120 : ¬ InkC c → ∀ st : MachineState, Tail m0 m1 A M R st.data → reg st.data .r8 = mapA →
      st.pc = Host.addrOf (k + 120) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st :=
    fun hi st h h8 hpc ↦ from120 hp hM hc (ht.cons hi) (ih hi) h h8 hpc
  have a166 := fun {st : MachineState} (h : Tail m0 m1 A M R st.data) h8 h9 hlf hv hpc ↦
    from166 (st := st) hp hM hc ht hlf a120 h h8 h9 hv hpc
  -- RDI as the walk has it: `w` bytes past the character's start.
  have di : ∀ w : Nat, len [c] = w → st.data.regs.get64 .rdi =
      (Sym.ptr 2 (w : Int)).eval (roEnv st.data (rgC m0 (adr m0 (len (A ++ M ++ R))) w)) := fun w hw ↦ by
    refine h.rdi.trans ?_
    show _ = adr m0 (len (A ++ M ++ R)) + BitVec.ofInt 64 (w : Int)
    rw [BitVec.ofInt_natCast, addr_add, ← List.append_assoc (A ++ M), len_append (A ++ M ++ R), hw]
  have rb := fun (w j : Nat) (b : UInt8) (hb : (String.utf8EncodeChar c)[j]? = some b) ↦
    byte_load (w := w) hM h.st hc' hb
  rcases char_cases c with ⟨x, hu, hx⟩ | ⟨x, y, hu, hx, hy⟩ | ⟨x, y, z, hu, hx, hy, hz⟩ |
    ⟨x, y, z, t, hu, hx, hy, hz, ht⟩
  · have hw : len [c] = 1 := by rw [len_single, hu]; rfl
    have l0 := rb 1 0 x (by rw [hu]; rfl)
    refine ro_walk hp w123a (rgC_ok hM h.st hc' hw) (cutC_match h.st ⟨di 1 hw, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact no (neg_val l0) (by omega) hcd.1
    · obtain ⟨h1, h2, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      refine a120 (fun ⟨b, hb, h3⟩ ↦ ?_) st' h1 h2 hs
      obtain ⟨rfl, -⟩ := List.cons.inj (hu.symm.trans hb)
      exact no (nine_byte l0 hx).2 h3.2.2 hcd.1
    · obtain ⟨h1, h2, h3, h4⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      refine a166 h1 h2 h3 (fun hb ↦ ?_) (fun b hb ↦ ?_) hs
      · obtain ⟨rfl, -⟩ := List.cons.inj (hu.symm.trans hb)
        exact no' (nine_byte l0 hx).2 (by decide) hcd.1
      · obtain ⟨rfl, -⟩ := List.cons.inj (hu.symm.trans hb)
        exact (h4 rfl).trans (nine_byte l0 hx).1
  · have hw : len [c] = 2 := by rw [len_single, hu]; rfl
    have l0 := rb 2 0 x (by rw [hu]; rfl)
    have l1 := rb 2 1 y (by rw [hu]; rfl)
    unfold Cont at hy
    refine ro_walk hp w123b (rgC_ok hM h.st hc' hw) (cutC_match h.st ⟨di 2 hw, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · obtain ⟨h1, h2, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      exact a120 (fun ⟨b, hb, _⟩ ↦ nomatch hu.symm.trans hb) st' h1 h2 hs
    · obtain ⟨h1, h2, h3, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      exact a166 h1 h2 h3 (fun hb ↦ nomatch hu.symm.trans hb) (fun b hb ↦ nomatch hu.symm.trans hb) hs
    · exact no' (first_val l0) (by omega) hcd.1
    · exact no' (neg_val l1) (by omega) hcd.2.1
    · exact no' (neg_val l1) (by omega) hcd.2.1
  · have hw : len [c] = 3 := by rw [len_single, hu]; rfl
    have l0 := rb 3 0 x (by rw [hu]; rfl)
    have l1 := rb 3 1 y (by rw [hu]; rfl)
    have l2 := rb 3 2 z (by rw [hu]; rfl)
    unfold Cont at hy hz
    refine ro_walk hp w123c (rgC_ok hM h.st hc' hw) (cutC_match h.st ⟨di 3 hw, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact no (first_val l1) (by omega) hcd.2.1
    · exact no (first_val l1) (by omega) hcd.2.1
    · obtain ⟨h1, h2, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      exact a120 (fun ⟨b, hb, _⟩ ↦ nomatch hu.symm.trans hb) st' h1 h2 hs
    · obtain ⟨h1, h2, h3, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      exact a166 h1 h2 h3 (fun hb ↦ nomatch hu.symm.trans hb) (fun b hb ↦ nomatch hu.symm.trans hb) hs
    · exact no' (first_val l0) (by omega) hcd.1
    · exact no' (neg_val l2) (by omega) hcd.2.1
    · exact no' (neg_val l2) (by omega) hcd.2.1
  · have hw : len [c] = 4 := by rw [len_single, hu]; rfl
    have l1 := rb 4 1 y (by rw [hu]; rfl)
    have l2 := rb 4 2 z (by rw [hu]; rfl)
    have l3 := rb 4 3 t (by rw [hu]; rfl)
    unfold Cont at hy hz ht
    refine ro_walk hp w123d (rgC_ok hM h.st hc' hw) (cutC_match h.st ⟨di 4 hw, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact no (first_val l2) (by omega) hcd.2.1
    · exact no (first_val l2) (by omega) hcd.2.1
    · exact no (first_val l1) (by omega) hcd.2.1
    · exact no (first_val l1) (by omega) hcd.2.1
    · obtain ⟨h1, h2, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      exact a120 (fun ⟨b, hb, _⟩ ↦ nomatch hu.symm.trans hb) st' h1 h2 hs
    · obtain ⟨h1, h2, h3, -⟩ := leaf123 h h8 hw hm hd (by decide +kernel)
      exact a166 h1 h2 h3 (fun hb ↦ nomatch hu.symm.trans hb) (fun b hb ↦ nomatch hu.symm.trans hb) hs
    · exact no' (neg_val l3) (by omega) hcd.2.1
    · exact no' (neg_val l3) (by omega) hcd.2.1

/-- **From `123`**: the loop over the last characters, at the end of `R` and `c`. -/
theorem from123 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {A M : List Char} : ∀ (d : Nat) {R Z : List Char} {c : Char},
    R.length = d → cs = A ++ (M ++ (R ++ ([c] ++ Z))) → Trimmed A M Z →
      ∀ st : MachineState, Tail m0 m1 A M (R ++ [c]) st.data →
      reg st.data .r8 = mapA → st.pc = Host.addrOf (k + 123) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  intro d
  induction d with
  | zero =>
    intro R Z c hd0 hc ht st h h8 hpc
    exact step123 hp hM ht (fun _ R' c' hR ↦ by
      rw [hR, List.length_append] at hd0
      exact absurd hd0 (by simp)) hc st h h8 hpc
  | succ d ih =>
    intro R Z c hd0 hc ht st h h8 hpc
    refine step123 hp hM ht (fun hi R' c' hR st' h' h8' hpc' ↦ ?_) hc st h h8 hpc
    subst hR
    refine ih (R := R') (Z := [c] ++ Z) (c := c') (by simpa using hd0) ?_ (ht.cons hi) st' h' h8' hpc'
    rw [hc]
    simp only [List.append_assoc]

/-- **From `107`**: `A` dropped, `M` the first kept character or none, `R` the rest. -/
theorem from107 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {A M R : List Char} (hc : cs = A ++ (M ++ R))
    (ht : Trimmed A M [])
    {st : MachineState} (h : Tail m0 m1 A M R st.data) (hpc : st.pc = Host.addrOf (k + 107)) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk hp w107 (rg_ok hM h.st) (cut_match h.st trivial trivial) hpc (by decide +kernel)
    ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
  · have he : reg st.data .rsi = reg st.data .rdi := of_eq hcd.1
    rw [h.rsi, h.rdi] at he
    have hl : len (A ++ M ++ R) < 2 ^ 64 := by
      rw [List.append_assoc, ← hc]
      exact hM.lt
    obtain rfl := no_rest hl he
    exact from197 hp hM (h.st.step hm hd) hs hc ht ((regK hm .rcx).trans h.rcx)
      ((regK hm .rdx).trans h.rdx)
  · have hne : reg st.data .rsi ≠ reg st.data .rdi := of_ne hcd.1
    rcases List.eq_nil_or_concat R with hR | ⟨R', c, hR⟩
    · refine absurd ?_ hne
      rw [h.rsi, h.rdi, hR, List.append_nil]
    · rw [List.concat_eq_append] at hR
      subst hR
      refine from123 hp hM _ (R := R') (Z := []) (c := c) rfl (by rw [hc, List.append_nil]) ht st'
        ⟨h.st.step hm hd, (regK hm .rcx).trans h.rcx, (regK hm .rdx).trans h.rdx,
          (regK hm .rsi).trans h.rsi, (regK hm .rdi).trans h.rdi⟩ (regV hm .r8 (.label whiteMap)) hs

/-! ## The loop over the first characters -/

/-- **From `19`**: the first character is dropped; the string ends, or the next one is next (`ih`). -/
theorem from19 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {A Z : List Char} (hc : cs = A ++ Z)
    (hA : ∀ c ∈ A, ¬ InkC c)
    (ih : ∀ c Z', Z = c :: Z' → ∀ st : MachineState, At22 m0 m1 cs A st.data → st.pc = Host.addrOf (k + 22) →
      Eventually (step1 Host.exe) (Goal m0 m1 cs) st)
    {st : MachineState} (h : St m0 m1 st.data) (h8 : reg st.data .r8 = mapA)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 (len A))
    (hsi : reg st.data .rsi = adr m0 (len A)) (hdi : reg st.data .rdi = adr m0 (len cs))
    (hpc : st.pc = Host.addrOf (k + 19)) : Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk hp w19 (rg_ok hM h) (cut_match h trivial trivial) hpc (by decide +kernel)
    ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
  · have he : reg st.data .rsi = reg st.data .rdi := of_eq hcd.1
    rw [hsi, hdi, hc] at he
    obtain rfl := no_rest (by rw [← hc]; exact hM.lt) he
    rw [List.append_nil] at hc
    exact from197 hp hM (h.step hm hd) hs (A := []) (N := []) (Z := cs) rfl
      ⟨fun _ h ↦ (nomatch h), by rw [hc]; exact hA, fun N' c h ↦ by simp at h⟩ (regV hm .rcx (.lit 0))
      (regV hm .rdx (.lit 0))
  · have hne : reg st.data .rsi ≠ reg st.data .rdi := of_ne hcd.1
    cases Z with
    | nil =>
      refine absurd ?_ hne
      rw [hsi, hdi, hc, List.append_nil]
    | cons c Z' =>
      exact ih c Z' rfl st' ⟨h.step hm hd, (regK hm .r8).trans h8, (regK hm .rdx).trans hdx,
        (regK hm .rsi).trans hsi, (regK hm .rdi).trans hdi⟩ hs

/-- **From `65`**: the character `c` after `A` is dropped or kept. -/
theorem from65 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) {A Z : List Char} {c : Char} (hc : cs = A ++ ([c] ++ Z))
    (hA : ∀ c ∈ A, ¬ InkC c)
    (ih : ¬ InkC c → ∀ c' Z', Z = c' :: Z' → ∀ st : MachineState, At22 m0 m1 cs (A ++ [c]) st.data →
      st.pc = Host.addrOf (k + 22) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st)
    {st : MachineState} (h : At65 m0 m1 cs A c (len [c]) st.data) (hpc : st.pc = Host.addrOf (k + 65)) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  refine ro_walk_all out65 hp w65 (rg_ok hM h.st) (cut_match h.st ⟨h.r8, trivial⟩ ⟨low8_lt _ _, trivial⟩) hpc
    (by decide +kernel) (by decide +kernel) fun lf hlf st' hm hcd hs hd ↦ ?_
  simp only [out65, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h0⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hlf
  have hst := h.st.step hm hd h2
  have hsi : reg st'.data .rsi = adr m0 (len (A ++ [c])) := by
    rw [len_append]
    exact (hm.regs .rsi _ h4).trans h.rsi
  have hdi := (hm.regs .rdi _ h5).trans h.rdi
  have hdx : reg st'.data .rdx = BitVec.ofNat 64 (len (A ++ [c])) := by
    refine (hm.regs .rdx _ h6).trans (add64.trans ?_)
    rw [sub64]
    show reg st.data .rcx + (reg st.data .rsi - reg st.data .r10) = _
    rw [h.rcx, h.rsi, h.r10, len_append,
      show adr m0 (len A + len [c]) = adr m0 (len A) + BitVec.ofNat 64 (len [c]) from
        (addr_add _ _ _).symm, BitVec.ofNat_add]
    congr 1
    rw [BitVec.add_comm (adr m0 (len A)), BitVec.add_sub_cancel]
  obtain ⟨i, hi, he⟩ := atOne_iff h1
  rw [he] at hs h7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have hc' : cs = (A ++ [c]) ++ Z := by rw [hc, List.append_assoc]
  rcases hi with rfl | rfl
  · have hi := white_ink h.r9 hcd (by simpa [atOne] using h7)
    refine from19 hp hM hc' (fun x hx ↦ ?_) (ih hi) hst (hm.regs .r8 _ h0) hdx hsi hdi hs
    exact (List.mem_append.mp hx).elim (hA x) fun h ↦ List.mem_singleton.mp h ▸ hi
  · have hlf : ¬ LfC c := fun hb ↦ by
      have h8 : lf.conds.contains (cNine .r9, false) = true := by simpa [atOne] using h7
      exact no' (nine_val (h.r9 _ hb)) (by decide) (cond_of hcd (List.contains_iff_mem.mp h8))
    exact from107 hp hM hc
      (Trimmed.keep (M := []) (N := []) ⟨hA, fun _ h ↦ (nomatch h), fun _ _ h ↦ by simp at h⟩ hlf)
      ⟨hst, (hm.regs .rcx _ h3).trans h.rcx, hdx, hsi, hdi.trans (by rw [← hc'])⟩ hs

/-- A leaf of `22` that read the character. -/
theorem leaf22 {A : List Char} {c : Char} {st st' : MachineState} (h : At22 m0 m1 cs A st.data) {w : Nat} {S : SState}
    (hm : Match (roEnv st.data (rgC m0 (adr m0 (len A)) w)) S st'.data)
    (hd : st'.data.dmem = st.data.dmem) (hk : to65 w S = true)
    (hv : ∀ b, String.utf8EncodeChar c = [b] → w = 1 ∧
      (zb 0).eval (roEnv st.data (rgC m0 (adr m0 (len A)) w)) = BitVec.ofNat 64 b.toNat) :
    At65 m0 m1 cs A c w st'.data := by
  simp only [to65, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hk
  refine ⟨h.st.step hm hd h1, (hm.regs .r8 _ h2).trans h.r8, (hm.regs .rcx _ h3).trans h.rdx,
    fun b hb ↦ (hm.regs .r9 _ (by simpa [(hv b hb).1] using h7)).trans (hv b hb).2,
    (hm.regs .r10 _ h4).trans (BitVec.add_zero _), (hm.regs .rsi _ h5).trans ?_, (hm.regs .rdi _ h6).trans h.rdi⟩
  show adr m0 (len A) + BitVec.ofInt 64 (w : Int) = _
  rw [BitVec.ofInt_natCast, addr_add]

/-- One character of the loop over the first characters. -/
theorem step22 {A Z : List Char} {c : Char} (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1)
    (hc : cs = A ++ (c :: Z)) (hA : ∀ c ∈ A, ¬ InkC c)
    (ih : ¬ InkC c → ∀ c' Z', Z = c' :: Z' → ∀ st : MachineState, At22 m0 m1 cs (A ++ [c]) st.data →
      st.pc = Host.addrOf (k + 22) → Eventually (step1 Host.exe) (Goal m0 m1 cs) st)
    (st : MachineState) (h : At22 m0 m1 cs A st.data) (hpc : st.pc = Host.addrOf (k + 22)) :
    Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  have hc : cs = A ++ ([c] ++ Z) := hc
  have si : ∀ w : Nat, st.data.regs.get64 .rsi =
      (Sym.ptr 2 0).eval (roEnv st.data (rgC m0 (adr m0 (len A)) w)) := fun w ↦
    h.rsi.trans (BitVec.add_zero _).symm
  have rb := fun (w j : Nat) (b : UInt8) (hb : (String.utf8EncodeChar c)[j]? = some b) ↦
    byte_load (w := w) hM h.st hc hb
  have a65 := fun {st : MachineState} (h : At65 m0 m1 cs A c (len [c]) st.data) hpc ↦
    from65 (st := st) hp hM hc hA ih h hpc
  rcases char_cases c with ⟨x, hu, hx⟩ | ⟨x, y, hu, hx, -⟩ | ⟨x, y, z, hu, hx, -⟩ | ⟨x, y, z, t, hu, hx, -⟩
  · have hw : len [c] = 1 := by rw [len_single, hu]; rfl
    rw [hw] at a65
    have l0 := rb 1 0 x (by rw [hu]; rfl)
    refine ro_walk hp w22a (rgC_ok hM h.st hc hw) (cutC_match h.st ⟨si 1, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact no (hi_val l0) (by omega) hcd.1
    · refine a65 (leaf22 h hm hd (by decide +kernel) fun b hb ↦ ?_) hs
      obtain ⟨rfl, -⟩ := List.cons.inj (hu.symm.trans hb)
      exact ⟨rfl, zext_byte l0⟩
  · have hw : len [c] = 2 := by rw [len_single, hu]; rfl
    rw [hw] at a65
    have l0 := rb 2 0 x (by rw [hu]; rfl)
    refine ro_walk hp w22b (rgC_ok hM h.st hc hw) (cutC_match h.st ⟨si 2, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact a65 (leaf22 h hm hd (by decide +kernel) fun b hb ↦ nomatch hu.symm.trans hb) hs
    · exact no' (two_val l0) (by omega) hcd.1
    · exact no' (hi_val l0) (by omega) hcd.1
  · have hw : len [c] = 3 := by rw [len_single, hu]; rfl
    rw [hw] at a65
    have l0 := rb 3 0 x (by rw [hu]; rfl)
    refine ro_walk hp w22c (rgC_ok hM h.st hc hw) (cutC_match h.st ⟨si 3, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact no (two_val l0) (by omega) hcd.1
    · exact a65 (leaf22 h hm hd (by decide +kernel) fun b hb ↦ nomatch hu.symm.trans hb) hs
    · exact no' (three_val l0) (by omega) hcd.1
    · exact no' (hi_val l0) (by omega) hcd.1
  · have hw : len [c] = 4 := by rw [len_single, hu]; rfl
    rw [hw] at a65
    have l0 := rb 4 0 x (by rw [hu]; rfl)
    refine ro_walk hp w22d (rgC_ok hM h.st hc hw) (cutC_match h.st ⟨si 4, trivial⟩) hpc (by decide +kernel)
      ⟨fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_, fun st' hm hcd hs hd ↦ ?_,
        fun st' hm hcd hs hd ↦ ?_, trivial⟩
    · exact no (two_val l0) (by omega) hcd.1
    · exact no (three_val l0) (by omega) hcd.1
    · exact a65 (leaf22 h hm hd (by decide +kernel) fun b hb ↦ nomatch hu.symm.trans hb) hs
    · exact no' (hi_val l0) (by omega) hcd.1

/-- **From `22`**: the loop over the first characters. -/
theorem from22 (hp : NativeRustcX64.Placed code k) (hM : Mid m0 cs m1) : ∀ (Z A : List Char) (c : Char), cs = A ++ (c :: Z) →
    (∀ c ∈ A, ¬ InkC c) → ∀ st : MachineState, At22 m0 m1 cs A st.data → st.pc = Host.addrOf (k + 22) →
      Eventually (step1 Host.exe) (Goal m0 m1 cs) st := by
  intro Z
  induction Z with
  | nil => exact fun A c hc hA st h hpc ↦ step22 hp hM hc hA (fun _ _ _ hZ ↦ nomatch hZ) st h hpc
  | cons c' Z ih =>
    refine fun A c hc hA st h hpc ↦ step22 hp hM hc hA (fun hi c'' Z' hZ st' h' hpc' ↦ ?_) st h hpc
    cases hZ
    exact ih (A ++ [c]) c' (by rw [hc, List.append_assoc]; rfl)
      (fun x hx ↦ (List.mem_append.mp hx).elim (hA x) fun h ↦ List.mem_singleton.mp h ▸ hi) st' h' hpc'

/-! ## The entry -/

/-- The entry: the contract's precondition, the string's characters named. -/
structure Entry (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (cs : List Char) : Prop where
  ok : CallOk rt S σ [] m0
  src : CallerBytes σ S m0 (reg m0 .rdi) (reg m0 .rsi).toNat
  txt : BytesAt m0.dmem (reg m0 .rdi) (enc cs)
  len : len cs = (reg m0 .rsi).toNat
  tab : CallerBytes σ S m0 mapA 256

variable {rt : Runtime} {S : Nat} {σ : RtState}

omit [Host] in
/-- A caller's byte is not among the two pushed words. -/
theorem not_pushed (h1 : 16 ≤ (rspOf m0).toNat) {S : Nat} (hS : 16 ≤ S) (h2 : S ≤ (rspOf m0).toNat)
    (h3 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} (hp : ¬ scratchRet m0 S p) :
    ¬ ((fr m0).toNat ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 24) := fun h ↦ hp (by
  have hf : (fr m0).toNat = (rspOf m0).toNat - 16 := toNat_sub_of_le (S := 16) h1
  rw [scratchRet_iff h2 h3]
  omega)

/-- The environment of the entry's walk: the frame is written. -/
def env0 (m0 : MachineData) : Env := { Env.ofMachine m0 (rg m0) (fun _ ↦ 0) 0 with roRegions := [1] }

/-- **The entry's walk.** -/
theorem from0 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ m0 cs) (hS : 16 ≤ S) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, Mid m0 cs st.data → Kept m0.dmem st.data.dmem →
      SameOutside m0.dmem st.data.dmem (scratch m0 S) → st.data.df = m0.df →
      (∀ r ∈ [Reg64.r14, .r12, .r13, .r15], reg st.data r = reg m0 r) →
      Eventually (step1 Host.exe) (Goal m0 st.data cs) st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hst := he.ok.1.1.1
  have h2 := hst.1
  have h3 := hst.2.1
  have h1 : 16 ≤ (rspOf m0).toNat := by omega
  have hf : (fr m0).toNat = (rspOf m0).toNat - 16 := toNat_sub_of_le (S := 16) h1
  have hfn : NoWrap (fr m0) 24 := by unfold NoWrap; omega
  have hfm : Mapped m0.dmem (fr m0) 24 := fun i hi ↦ by
    refine stackOk_mapped hst ?_
    rw [scratchRet_iff h2 h3, toNat_add_of_lt (by omega)]
    omega
  have hpr : fr m0 + 16#64 = rspOf m0 := BitVec.sub_add_cancel _ _
  have hwf : (env0 m0).WFRo := wfRo_split [(fr m0, 24)] [(mapA, 256)] rfl rfl (fun r hr ↦ by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hfm, hfn⟩
      · exact ⟨he.tab.1, he.tab.2.1⟩) (List.pairwise_singleton _ _) fun w hw r hr ↦ by
    rw [List.mem_singleton] at hw hr
    subst hw hr
    refine Or.symm (apart_of_off (Nat.succ_pos 255) (Nat.succ_pos 23) he.tab.2.1 hfn fun i hi hin ↦ ?_)
    exact not_pushed h1 hS h2 h3 (he.tab.2.2 i hi).2 ((Sym.inRange_iff hfn).mp hin)
  have hmatch : Match (env0 m0) entry m0 := match_ofMachine_ro (m := m0) (ro := [1])
    (sregions := [24, 256]) (regions := [(fr m0, 24), (mapA, 256)]) (vars := fun _ ↦ 0) (ret := 0)
    (labels := [(whiteMap, 1)]) (bounds := []) (aliases := []) (known := [(.rsp, .ptr 0 16)]) ⟨rfl, rfl, trivial⟩
    ⟨hpr.symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  -- What both leaves have.
  have common : ∀ (S1 : SState) (st : MachineState), Match (env0 m0) S1 st.data → Kept m0.dmem st.data.dmem →
      SameOutside m0.dmem st.data.dmem (InLim (env0 m0) [(0, 0, 16)]) →
      ((List.range 8).all fun i ↦ findWrite 0 (0 + i) S1.mem == some (.reg .rbx, i)) = true →
      ((List.range 8).all fun i ↦ findWrite 0 (8 + i) S1.mem == some (.reg .rbp, i)) = true →
      (S1.reg .rsp == some (.ptr 0 0) && S1.reg .rax == some (.reg .rdi) &&
        [Reg64.r14, .r12, .r13, .r15].all fun r ↦ S1.reg r == some (.reg r)) = true →
      Mid m0 cs st.data ∧ SameOutside m0.dmem st.data.dmem (scratch m0 S) ∧ St m0 st.data st.data ∧
        ∀ r ∈ [Reg64.r14, .r12, .r13, .r15], reg st.data r = reg m0 r := by
    intro S1 st hm hk hs w0 w8 hr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
    have hin : ∀ p, InLim (env0 m0) [(0, 0, 16)] p → (fr m0).toNat ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 16 :=
      fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        cases hb
        exact ⟨h4, h5⟩
    have off : ∀ p, ¬ scratchRet m0 S p → st.data.dmem.get? p = m0.dmem.get? p := fun p hp ↦ hs p fun hl ↦ by
      have := hin p hl
      exact not_pushed h1 hS h2 h3 hp ⟨this.1, by omega⟩
    have wr : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 24 →
        ((List.range 8).all fun i ↦ findWrite 0 (o + i) S1.mem == some (.reg r, i)) = true →
        WordAt st.data.dmem (fr m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
      word_written hm (r := 0) (b := fr m0) (sz := 24) rfl ho (v := .reg r)
        (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    refine ⟨⟨⟨fun i hi ↦ hk _ (hfm i hi), hfn⟩, ⟨fun i hi ↦ hk _ (he.tab.1 i hi), he.tab.2.1⟩, ?_, ?_,
      by rw [he.len]; exact (reg m0 .rsi).isLt,
      wr 0 .rbx (by decide) w0, wr 8 .rbp (by decide) w8, ?_, hm.regs .rax _ hr.1.2⟩, ?_, ?_, fun r hr' ↦
        hm.regs r _ (hr.2 r hr')⟩
    · rw [he.len]
      exact ⟨fun i hi ↦ hk _ (he.src.1 i hi), he.src.2.1⟩
    · intro i hi
      rw [off _ (he.src.2.2 i (he.len ▸ hi)).2]
      exact he.txt i hi
    · rw [show fr m0 + BitVec.ofNat 64 16 = rspOf m0 from hpr]
      refine (ret_word hst).2.of_agree fun i hi ↦ hs _ fun hl ↦ ?_
      have := (hin _ hl).2
      rw [toNat_add_of_lt (by omega)] at this
      omega
    · refine hs.mono fun p hp ↦ ?_
      have := hin p hp
      rw [scratch_iff h2]
      omega
    · exact ⟨rfl, (hm.regs .rsp _ hr.1.1).trans (BitVec.add_zero _), fun _ _ ↦ rfl, rfl⟩
  refine walk_run hp wEntry hwf (fun lf hlf ↦ ?_) rfl hmatch [(0, 0, 16)] (fun lf hlf ↦ ?_)
    fun lf hlf st h hk hs ↦ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf <;>
    rcases hlf with rfl | rfl
  · exact trivial
  · exact trivial
  · exact by decide +kernel
  · exact by decide +kernel
  · -- An empty string.
    obtain ⟨hm, hc, hs1⟩ := h
    obtain ⟨hM, h4, h5, h6⟩ := common _ st hm hk hs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine cont st hM hk h4 hm.df h6 ?_
    have hz : reg m0 .rsi = 0#64 := and64.symm.trans (of_eq hc.1)
    have hcs : len cs = 0 := by rw [he.len, hz]; rfl
    have hdi : reg st.data .rdi = adr m0 (len cs) := by
      refine (hm.regs .rdi (.bin .add .W64 (.reg .rsi) (.reg .rdi)) (by decide +kernel)).trans (add64.trans ?_)
      show reg m0 .rsi + reg m0 .rdi = _
      rw [hcs, hz, BitVec.add_comm]
    exact from107 hp hM (A := []) (M := []) (R := cs) rfl
      ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ _ h ↦ by simp at h⟩
      ⟨h5, hm.regs .rcx (.lit 0) (by decide +kernel), hm.regs .rdx (.lit 0) (by decide +kernel),
        (hm.regs .rsi (.reg .rdi) (by decide +kernel)).trans (BitVec.add_zero _).symm, hdi⟩ hs1
  · obtain ⟨hm, hc, hs1⟩ := h
    obtain ⟨hM, h4, h5, h6⟩ := common _ st hm hk hs (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine cont st hM hk h4 hm.df h6 ?_
    have hz : reg m0 .rsi ≠ 0#64 := fun h ↦ of_ne hc.1 (and64.trans h)
    have hdi : reg st.data .rdi = adr m0 (len cs) := by
      refine (hm.regs .rdi (.bin .add .W64 (.reg .rsi) (.reg .rdi)) (by decide +kernel)).trans (add64.trans ?_)
      show reg m0 .rsi + reg m0 .rdi = _
      rw [he.len, adr, ofNat_self, BitVec.add_comm]
    have key : ∀ cs' : List Char, cs = cs' → Eventually (step1 Host.exe) (Goal m0 st.data cs) st := fun cs' hcs ↦ by
      cases cs' with
      | nil =>
        refine absurd (BitVec.eq_of_toNat_eq ?_) hz
        rw [← he.len, hcs]
        rfl
      | cons c Z =>
        exact from22 hp hM Z [] c hcs (fun _ h ↦ nomatch h) st ⟨h5, hm.regs .r8 (.label whiteMap) (by decide +kernel),
          hm.regs .rdx (.lit 0) (by decide +kernel),
          (hm.regs .rsi (.reg .rdi) (by decide +kernel)).trans (BitVec.add_zero _).symm, hdi⟩ hs1
    exact key cs rfl

end

/-- **`trim_matches` meets its contract**, with 16 bytes of stack. -/
theorem trim_spec_parallel [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S : Nat} (hS : 16 ≤ S) :
    TrimSpec trimParallelLabel rt S := by
  rintro σ m0 ⟨h0, hs, ⟨cs, ht, hn⟩, hmap, -⟩
  rw [show Kraken.label! trimParallelLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine from0 hp ⟨h0, hs, ht, hn, hmap⟩ hS fun st hM hk hso hdf hr h ↦ h.mono fun st' hg ↦ .inl ?_
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6, h7⟩, A, N, Z, hc, h10, h8, h9⟩ := hg
  have hlen : len A + len N ≤ (reg m0 .rsi).toNat := by
    rw [← show len cs = (reg m0 .rsi).toNat from hn, hc, len_append, len_append]
    omega
  have hN : (reg st'.data .rdx).toNat = len N := by
    have := (reg m0 .rsi).isLt
    rw [h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h1, h2, ?_, ?_, ⟨len A, h8, by rw [hN]; exact hlen⟩, ?_⟩
  · refine Eff.of_scratch h0 (h3 ▸ hk) (h3 ▸ hso) (fun r hr' ↦ ?_) (h4.trans (hdf.trans h0.1.2.1))
    cases r <;> first
      | (cases hr'; done)
      | exact h5
      | exact h6
      | exact (h7 _ (by simp)).trans (hr _ (by simp))
  · rw [h3, hN, h8]
    exact strAt_part hM.txt hc
  · rw [h8, hN, ← show len cs = (reg m0 .rsi).toNat from hn]
    exact trimLine ht hc h10

#guard_axioms trim_spec_parallel

end

end ProverAsm.Runtime.Topo.TrimPar
