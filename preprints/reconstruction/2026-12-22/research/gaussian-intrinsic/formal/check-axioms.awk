# Graviterra. Lean can wrap a long declaration's list of axioms at commas.
# Reassemble only those lists. Reject an unexpected continuation or token.
function reject(line) {
    print "Unexpected axiom report at line " NR ": " line > "/dev/stderr"
    exit 1
}
/depends on axioms:/ {
    report = $0
    while (report ~ /,$/) {
        if ((getline more) != 1 || more !~ /^[[:blank:]]+[^[:blank:]]/) reject(report)
        sub(/^[[:blank:]]+/, "", more)
        report = report " " more
    }
    if (report !~ /depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/) reject(report)
    print report
}
/does not depend on any axioms/ { print }
