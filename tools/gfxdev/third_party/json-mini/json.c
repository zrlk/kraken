/*
 * json-mini: minimal JSON parser implementing the json-c subset declared in
 * json.h. Strings support the escapes \" \\ \/ \b \f \n \r \t
 * and \uXXXX (BMP code points only, encoded as UTF-8).
 */
#include "json.h"

#include <ctype.h>
#include <stdlib.h>
#include <string.h>

struct member {
    char *key;
    struct json_object *val;
    struct member *next;
};

struct json_object {
    enum json_type type;
    int refs;
    int64_t i;
    double d;
    char *s;
    struct member *members;     /* object members or array elements (key NULL) */
};

static struct json_object *
new_obj(enum json_type t)
{
    struct json_object *o = calloc(1, sizeof(*o));
    if (o != NULL) {
        o->type = t;
        o->refs = 1;
    }
    return o;
}

int
json_object_put(struct json_object *o)
{
    struct member *m, *n;

    if (o == NULL) {
        return 0;
    }
    if (--o->refs > 0) {
        return 0;
    }
    for (m = o->members; m != NULL; m = n) {
        n = m->next;
        free(m->key);
        json_object_put(m->val);
        free(m);
    }
    free(o->s);
    free(o);
    return 1;
}

/* ---- parser ---- */

struct parser {
    const char *p;
    int depth;
};

static void
skip_ws(struct parser *ps)
{
    while (*ps->p == ' ' || *ps->p == '\t' || *ps->p == '\n' || *ps->p == '\r') {
        ps->p++;
    }
}

static struct json_object *parse_value(struct parser *ps);

static int
hexval(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static char *
parse_string_raw(struct parser *ps)
{
    size_t cap = 16, len = 0;
    char *out;

    if (*ps->p != '"') {
        return NULL;
    }
    ps->p++;
    out = malloc(cap);
    if (out == NULL) {
        return NULL;
    }
    for (;;) {
        unsigned char c = (unsigned char)*ps->p;
        char buf[4];
        size_t n = 0;

        if (c == '\0' || c < 0x20) {
            free(out);
            return NULL;
        }
        ps->p++;
        if (c == '"') {
            break;
        }
        if (c == '\\') {
            char e = *ps->p++;
            switch (e) {
            case '"': buf[n++] = '"'; break;
            case '\\': buf[n++] = '\\'; break;
            case '/': buf[n++] = '/'; break;
            case 'b': buf[n++] = '\b'; break;
            case 'f': buf[n++] = '\f'; break;
            case 'n': buf[n++] = '\n'; break;
            case 'r': buf[n++] = '\r'; break;
            case 't': buf[n++] = '\t'; break;
            case 'u': {
                unsigned cp = 0;
                int k;
                for (k = 0; k < 4; k++) {
                    int h = hexval(ps->p[k]);
                    if (h < 0) {
                        free(out);
                        return NULL;
                    }
                    cp = cp * 16 + (unsigned)h;
                }
                ps->p += 4;
                if (cp < 0x80) {
                    buf[n++] = (char)cp;
                } else if (cp < 0x800) {
                    buf[n++] = (char)(0xc0 | (cp >> 6));
                    buf[n++] = (char)(0x80 | (cp & 0x3f));
                } else {
                    buf[n++] = (char)(0xe0 | (cp >> 12));
                    buf[n++] = (char)(0x80 | ((cp >> 6) & 0x3f));
                    buf[n++] = (char)(0x80 | (cp & 0x3f));
                }
                break;
            }
            default:
                free(out);
                return NULL;
            }
        } else {
            buf[n++] = (char)c;
        }
        if (len + n + 1 > cap) {
            char *t;
            cap = (len + n + 1) * 2;
            t = realloc(out, cap);
            if (t == NULL) {
                free(out);
                return NULL;
            }
            out = t;
        }
        memcpy(out + len, buf, n);
        len += n;
    }
    out[len] = '\0';
    return out;
}

static int
append_member(char *key, struct json_object *val,
              struct member ***tail)
{
    struct member *m = calloc(1, sizeof(*m));
    if (m == NULL) {
        return -1;
    }
    m->key = key;
    m->val = val;
    **tail = m;
    *tail = &m->next;
    return 0;
}

static struct json_object *
parse_container(struct parser *ps, int is_obj)
{
    struct json_object *o = new_obj(is_obj ? json_type_object : json_type_array);
    struct member **tail;
    char close = is_obj ? '}' : ']';

    if (o == NULL) {
        return NULL;
    }
    tail = &o->members;
    ps->p++;
    skip_ws(ps);
    if (*ps->p == close) {
        ps->p++;
        return o;
    }
    for (;;) {
        char *key = NULL;
        struct json_object *v;

        skip_ws(ps);
        if (is_obj) {
            key = parse_string_raw(ps);
            if (key == NULL) {
                goto fail;
            }
            skip_ws(ps);
            if (*ps->p != ':') {
                free(key);
                goto fail;
            }
            ps->p++;
        }
        v = parse_value(ps);
        if (v == NULL || append_member(key, v, &tail) < 0) {
            free(key);
            json_object_put(v);
            goto fail;
        }
        skip_ws(ps);
        if (*ps->p == ',') {
            ps->p++;
            continue;
        }
        if (*ps->p == close) {
            ps->p++;
            return o;
        }
        goto fail;
    }
fail:
    json_object_put(o);
    return NULL;
}

static struct json_object *
parse_number(struct parser *ps)
{
    const char *start = ps->p;
    int is_double = 0;
    struct json_object *o;

    if (*ps->p == '-') {
        ps->p++;
    }
    if (!isdigit((unsigned char)*ps->p)) {
        return NULL;
    }
    while (isdigit((unsigned char)*ps->p)) {
        ps->p++;
    }
    if (*ps->p == '.') {
        is_double = 1;
        ps->p++;
        while (isdigit((unsigned char)*ps->p)) {
            ps->p++;
        }
    }
    if (*ps->p == 'e' || *ps->p == 'E') {
        is_double = 1;
        ps->p++;
        if (*ps->p == '+' || *ps->p == '-') {
            ps->p++;
        }
        while (isdigit((unsigned char)*ps->p)) {
            ps->p++;
        }
    }
    o = new_obj(is_double ? json_type_double : json_type_int);
    if (o == NULL) {
        return NULL;
    }
    if (is_double) {
        o->d = strtod(start, NULL);
        o->i = (int64_t)o->d;
    } else {
        o->i = strtoll(start, NULL, 10);
        o->d = (double)o->i;
    }
    return o;
}

static struct json_object *
parse_value(struct parser *ps)
{
    struct json_object *o = NULL;

    if (++ps->depth > 64) {
        return NULL;
    }
    skip_ws(ps);
    switch (*ps->p) {
    case '{':
        o = parse_container(ps, 1);
        break;
    case '[':
        o = parse_container(ps, 0);
        break;
    case '"': {
        char *s = parse_string_raw(ps);
        if (s != NULL) {
            o = new_obj(json_type_string);
            if (o == NULL) {
                free(s);
            } else {
                o->s = s;
            }
        }
        break;
    }
    case 't':
        if (strncmp(ps->p, "true", 4) == 0) {
            ps->p += 4;
            if ((o = new_obj(json_type_boolean)) != NULL) {
                o->i = 1;
            }
        }
        break;
    case 'f':
        if (strncmp(ps->p, "false", 5) == 0) {
            ps->p += 5;
            o = new_obj(json_type_boolean);
        }
        break;
    case 'n':
        if (strncmp(ps->p, "null", 4) == 0) {
            ps->p += 4;
            o = new_obj(json_type_null);
        }
        break;
    default:
        o = parse_number(ps);
        break;
    }
    ps->depth--;
    return o;
}

struct json_object *
json_tokener_parse(const char *str)
{
    struct parser ps = { str, 0 };
    struct json_object *o;

    if (str == NULL) {
        return NULL;
    }
    o = parse_value(&ps);
    if (o == NULL) {
        return NULL;
    }
    skip_ws(&ps);
    if (*ps.p != '\0') {
        json_object_put(o);
        return NULL;
    }
    return o;
}

/* ---- accessors ---- */

json_bool
json_object_object_get_ex(struct json_object *obj, const char *key,
                          struct json_object **value)
{
    struct member *m;

    if (value != NULL) {
        *value = NULL;
    }
    if (obj == NULL || obj->type != json_type_object) {
        return 0;
    }
    for (m = obj->members; m != NULL; m = m->next) {
        if (strcmp(m->key, key) == 0) {
            if (value != NULL) {
                *value = m->val;
            }
            return 1;
        }
    }
    return 0;
}

enum json_type
json_object_get_type(const struct json_object *obj)
{
    return obj == NULL ? json_type_null : obj->type;
}

int64_t
json_object_get_int64(const struct json_object *obj)
{
    if (obj == NULL) {
        return 0;
    }
    switch (obj->type) {
    case json_type_int:
    case json_type_double:
    case json_type_boolean:
        return obj->i;
    case json_type_string:
        return strtoll(obj->s, NULL, 10);
    default:
        return 0;
    }
}
