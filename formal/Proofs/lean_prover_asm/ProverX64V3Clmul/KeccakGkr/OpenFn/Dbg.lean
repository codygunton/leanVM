module
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.OpenFn
open ProverX64V3Clmul.KeccakGkr.ProveLayer (keepsBy)
public meta section
def lst (s : String) : String := (((s.splitOn ".").getLast!.replace ")" "")).replace "\n" ""
def wN (w : Width) : String := match w with | .W64 => "" | .W32 => "32" | .W16 => "16" | .W8 => "8"
def rN (r : Reg64) : String := lst (reprStr r)
mutual
partial def pp : Sym → String
  | .lit n => toString n | .reg r => rN r | .var i => s!"v{i}" | .ptr r o => s!"&{r}+{o}" | .label l => s!"L\"{l}\""
  | .load r o n => if r = 0 ∧ n = 8 ∧ 16 ≤ o then s!"f{o-16}" else s!"[{r}+{o}:{n}]" | .loadx r o i n => s!"[{r}+{o}+<{pp i}>:{n}]" | .retAddr => "RA"
  | .vreg r j => s!"{lst (reprStr r)}.{j}"
  | .bin o w a b => s!"({lst (reprStr o)}{wN w} {pp a} {pp b})" | .un o w a => s!"({((reprStr o).splitOn "UnOp.").getLast!}{wN w} {pp a})"
  | .tern o w a b c => s!"({lst (reprStr o)}{wN w} {pp a} {pp b} {pp c})" | .ite c a b => s!"(if {pb c} {pp a} {pp b})"
partial def pb : SBool → String
  | .lit b => toString b | .not b => s!"!{pb b}" | .and a b => s!"({pb a}&&{pb b})" | .or a b => s!"({pb a}||{pb b})"
  | .beq a b => s!"({pb a}=={pb b})" | .ite c a b => s!"(if {pb c} {pb a} {pb b})" | .cmp o w a b => s!"({lst (reprStr o)}{wN w} {pp a} {pp b})"
  | .msb w a => s!"(msb{wN w} {pp a})" | .flagCF => "CF" | .flagZF => "ZF" | .flagSF => "SF" | .flagOF => "OF"
end
def cutS (s : String) (n : Nat := 700) : String := if s.length ≤ n then s else (s.take n).toString ++ s!"…[{s.length}]"
/-- The leaves of a walk. -/
def showL (n : Nat) (lv : Option (List Leaf)) (vr : List RegMm := []) (rs : List Reg64 := allRegs) : String := Id.run do
  let some lv := lv | return "NONE"
  let mut o := s!"{lv.length} leaves"
  for lf in lv do
    o := o ++ s!"\n== {cutS (reprStr lf.stop) 200}"
    for c in lf.conds do o := o ++ s!"\n  cond {c.2} {cutS (pb c.1) n}"
    for r in rs do
      match lf.S.reg r with
      | some v => if pp v != rN r then o := o ++ s!"\n  {rN r} = {cutS (pp v) n}"
      | none => o := o ++ s!"\n  {rN r} = ?"
    for r in vr do
      match lf.S.vreg r with
      | some v => o := o ++ s!"\n  {lst (reprStr r)} = {v.map fun x ↦ cutS (pp x) n}"
      | none => o := o ++ s!"\n  {lst (reprStr r)} = ?"
    for w in lf.S.mem do o := o ++ s!"\n  mem {if w.r = 0 then s!"f{(w.off : Int)-16}" else s!"{w.r}+{w.off}"}:{w.n} = {cutS (pp w.v) n}"
  return o
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.Trace (writesIn)
/-- The parts of a place's check that fail. -/
def parts (T : To) (lf : Leaf) : List String := ([("stop", decide (lf.stop = T.stop)), ("wIn", writesIn (0 :: T.hp.map (·.1)) lf.S), ("rsp", decide (lf.S.reg .rsp = some (.ptr 0 (T.rsp : Int)))),
    ("fr", keepsBy 0 840 ((0, 16) :: T.fr) lf.S.mem), ("hp", T.hp.all (fun x ↦ (lf.S.regions[x.1]?).isSome && keepsBy x.1 (szOf lf.S x.1) x.2 lf.S.mem)), ("rbp", decide (lf.S.reg .rbp = some (.reg .rbp))), ("more", T.more lf.S)] ++
    T.regs.map (fun p ↦ (s!"reg {rN p.1}", decide (lf.S.reg p.1 = some p.2))) ++ T.words.map (fun w ↦ (s!"word {w.1}+{w.2.1}", decide (w.2.1 + 8 ≤ szOf lf.S w.1) && wroteAt w.1 w.2.1 8 w.2.2 lf.S.mem)) ++
    T.conds.map (fun c ↦ (s!"cond {pb c.1}", decide (c ∈ lf.conds)))).filterMap fun (s, b) ↦ if b then none else some s
/-- For each leaf and place, what fails. -/
def chk (lv : Option (List Leaf)) (Ts : List To) : String := match lv with
  | none => "NONE"
  | some lv => "\n".intercalate (lv.map fun lf ↦ s!"{cutS (reprStr lf.stop) 200}: {Ts.map fun T ↦ parts T lf}")
end
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
def v8 (b : Nat) : List Sym := (List.range 8).map fun j ↦ .var (b + j)
#eval IO.println (showL 260 (run code jumpTargets [] 737 (vS [] [] [(.rsp, .ptr 0 16)] [] [] [])))
#eval IO.println (showL 260 (run code jumpTargets [770] 760 (vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "malloc"⟩] [] [(.label "malloc@GOTPCREL", 1, 0)])))
